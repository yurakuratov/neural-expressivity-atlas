import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterTable

/-! Executable configurations for the binary-tape transducer. The zipper
stores only a finite portion of each tape, with blank cells beyond it. Each
transition refines the infinite-tape semantics used in the space proofs. -/
namespace SharedDNF.UniformDNF.Controller.CounterMachine
open Serialization Tape

structure TapeImage where
  left : List (Option Bool)
  right : List (Option Bool)

def TapeImage.view (t : TapeImage) : WorkTape :=
  ⟨t.left, fun i => t.right[i]?.join⟩

def TapeImage.act (t : TapeImage) (w : Option Bool) : Move → TapeImage
  | .stay => ⟨t.left, w :: t.right.tail⟩
  | .right => ⟨w :: t.left, t.right.tail⟩
  | .left =>
    match t.left with
    | [] => ⟨[], w :: t.right.tail⟩
    | a :: l => ⟨l, a :: w :: t.right.tail⟩

theorem TapeImage.act_correct (t : TapeImage) (w : Option Bool) (m : Move) :
    (t.act w m).view = t.view.act w m := by
  rcases t with ⟨l,r⟩
  cases m <;> cases l <;> cases r <;> simp only [act, view, WorkTape.act] <;>
    congr 1 <;> funext i <;> cases i <;> first | rfl | (rename_i i; cases i <;> rfl)

def TapeImage.advance (t : TapeImage) (p : Phase) : Option (Phase × TapeImage) := do
  let (next, w, m) ← transition p t.left.isEmpty t.right.head?.join
  return (next,t.act w m)

private theorem TapeImage.advance_correct (t : TapeImage) (p : Phase) :
    (t.advance p).map (fun (q,u) => (q,u.view)) = Tape.physicalStep p t.view := by
  have head : t.right.head?.join = t.view.right 0 := by cases t with | mk l r => cases r <;> rfl
  simp only [advance, Tape.physicalStep, head, show t.view.left = t.left from rfl]
  cases e : transition p t.left.isEmpty (t.view.right 0) with
  | none => rfl
  | some arm => rcases arm with ⟨q,w,m⟩; simp [act_correct]

structure Image (Q R : Nat) where
  control : Control Q R
  input : List Unit
  tapes : Vector TapeImage R

def Image.view (s : Image Q R) : Physical Q R :=
  ⟨s.control, s.input, fun i => (s.tapes.get i).view⟩

def Image.boot (pc : Fin Q) (xs : List Unit) : Image Q R :=
  ⟨.fetch pc,xs,Vector.replicate R ⟨[],[]⟩⟩

theorem Image.boot_correct (pc : Fin Q) (xs : List Unit) :
    (Image.boot (R := R) pc xs).view = encode (State.mk pc xs (fun _ => 0)) := by
  unfold boot view encode
  congr 1; funext i; simp [TapeImage.view, Tape.tape, Tape.digits, Vector.get]

/-- An instruction consults the same local symbols and uses the same finite
transition table as the reference model. Only the active work tape changes. -/
def Image.step (p : Program Q R) (s : Image Q R) : Option (Option Token × Image Q R) :=
  match s.control with
  | .fetch pc =>
    match p pc with
    | .inc r q => some (none, {s with control := .work r .carry q})
    | .dec r a b =>
      if (s.tapes.get r).right.head?.join.isNone then some (none, {s with control := .fetch b})
      else some (none, {s with control := .work r .borrow a})
    | .read a b => match s.input with
      | [] => some (none, {s with control := .fetch b})
      | _ :: xs => some (none, {s with control := .fetch a, input := xs})
    | .emit t q => some (some t, {s with control := .fetch q})
    | .halt => none
  | .work _ .done q => some (none, {s with control := .fetch q})
  | .work r ph q => do
    let (ph', t) ← (s.tapes.get r).advance ph
    return (none, {s with control := .work r ph' q, tapes := s.tapes.set r t})

theorem Image.step_correct (p : Program Q R) (s : Image Q R) :
    (s.step p).map (fun (tok,u) => (tok,u.view)) = physicalStep p s.view := by
  rcases s with ⟨ctrl,input,tapes⟩
  cases ctrl with
  | fetch pc =>
    cases ins : p pc <;> simp only [step, view, physicalStep, ins] <;> try rfl
    · rename_i r a b
      have head : (tapes.get r).right.head?.join = (tapes.get r).view.right 0 := by
        change _ = (tapes.get r).right[0]?.join; cases (tapes.get r).right <;> rfl
      rw [head]; split <;> rfl
    · cases input <;> rfl
  | work r ph q =>
    have next := TapeImage.advance_correct (tapes.get r) ph
    have set_eq (t : TapeImage) :
        (fun i => ((tapes.set r t).get i).view) = put (fun i => (tapes.get i).view) r t.view := by
      funext i; by_cases e : i = r
      · simp [put, Vector.get, e]
      · have ne : r.val ≠ i.val := fun h => e (Fin.ext h.symm)
        simp [put, Vector.get, e, ne]
    cases e : (tapes.get r).advance ph with
    | none => simp only [e, Option.map_none] at next; cases ph <;> simp [step,view,physicalStep,e,← next]
    | some v =>
      rcases v with ⟨ph',t⟩
      simp only [e, Option.map_some] at next
      cases ph <;> simp [step, view, physicalStep, e, ← next, set_eq]

/-- Execute at most fuel transitions, collecting the write-only output
externally. The reversed accumulator keeps execution tail recursive. -/
def Image.run (p : Program Q R) : Nat → Image Q R → List Token → Option (List Token × Image Q R)
  | 0, _, _ => none
  | n+1, s, acc =>
    match s.step p with
    | none => some (acc.reverse,s)
    | some (tok,u) => u.run p n (match tok with | some t => t::acc | none => acc)

/-- A proved halting run can be executed for sufficient fuel and produces
exactly its proved trace on the finite tapes. -/
theorem Image.run_complete {p : Program Q R} (path : Steps (physicalStep p) ok s out z) (halt : physicalStep p z = none)
    (im : Image Q R) (same : im.view = s) (acc : List Token) :
    ∃ fuel last, im.run p fuel acc = some (acc.reverse ++ out,last) ∧ last.view = z := by
  induction path generalizing im acc with
  | refl =>
    have mapped := im.step_correct p
    rw [same,halt] at mapped
    cases e : im.step p with
    | none => exact ⟨1,im,by simp [run,e],same⟩
    | some u => rw [e] at mapped; contradiction
  | @next s tok u out z _ tr _ ih =>
    have mapped := im.step_correct p
    rw [same,tr] at mapped
    cases e : im.step p with
    | none => rw [e] at mapped; contradiction
    | some pair =>
      rcases pair with ⟨t,next⟩
      simp only [e,Option.map_some, Option.some.injEq,Prod.mk.injEq] at mapped
      obtain ⟨rfl,view⟩ := mapped
      cases t with
      | none =>
        obtain ⟨n,last,result,endEq⟩ := ih halt next view acc
        exact ⟨n+1,last,by simpa [run,e] using result,endEq⟩
      | some t =>
        obtain ⟨n,last,result,endEq⟩ := ih halt next view (t::acc)
        exact ⟨n+1,last,by simpa [run,e,List.reverse_cons,List.append_assoc] using result,endEq⟩

#print axioms Image.run_complete
#print axioms Image.step_correct
end SharedDNF.UniformDNF.Controller.CounterMachine

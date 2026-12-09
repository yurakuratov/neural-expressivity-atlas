import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.TapeOutputQuery

/-! Read a little-endian numeric operand as the big-endian word used by
the Lemma 1 lookup layout. Walk to the other delimiter and exchange left
and right in the transition table. No extra tape cells are needed. -/
namespace SharedDNF.TapeDecider

private def mirror (t : Tape) : Tape := ⟨t.right,t.head,t.left⟩
private def flip : Motion → Motion
  | .left => .right
  | .right => .left
  | .stay => .stay

private theorem mirror_move (t : Tape) (w : Digit) (dir : Motion) :
    (mirror t).move w (flip dir) = mirror (t.move w dir) := by cases dir <;> rfl

private def reflected : OutputAction Q → OutputAction (Q+2)
  | .halt => .halt
  | .step q w dir bit => .step q.succ.succ w (flip dir) bit

def reversedInput (δ : Transducer Q) (entry : Fin Q) : Transducer (Q+2) := fun q a =>
  Fin.cases (.step 1 a .right none)
    (Fin.cases (if a=2 then .step entry.succ.succ a .stay none else .step 1 a .right none)
      (fun q => reflected (δ q a))) q

private theorem mirrored_run {δ : Transducer Q} (run : Emits δ space q t out) (entry : Fin Q) :
    Emits (reversedInput δ entry) space q.succ.succ (mirror t) out := by
  induction run with
  | halt fit stop =>
    exact .halt (by simpa [mirror,Tape.cells,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using fit)
      (by simp [reversedInput,mirror,stop,reflected])
  | step fit go rest ih =>
    exact .step (by simpa [mirror,Tape.cells,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using fit)
      (by simp [reversedInput,mirror,go,reflected]) (mirror_move .. ▸ ih)

private def atNext (past unread : List Digit) : Tape :=
  ⟨past,(unread++[2]).headD 0,(unread++[2]).tail⟩

private theorem seek_step (δ : Transducer Q) (entry : Fin Q) (a : Digit) :
    reversedInput δ entry 1 a = if a=2 then .step entry.succ.succ a .stay none else .step 1 a .right none := by
  rfl

private theorem seek (δ : Transducer Q) (entry : Fin Q) (unread past : List Digit)
    (bits : ∀ b ∈ unread, b ≠ 2) (fit : past.length+unread.length+1 ≤ space)
    (run : Emits (reversedInput δ entry) space entry.succ.succ ⟨unread.reverse++past,2,[]⟩ out) :
    Emits (reversedInput δ entry) space 1 (atNext past unread) out := by
  induction unread generalizing past with
  | nil =>
    exact Emits.step (q' := entry.succ.succ) (w := 2) (dir := .stay) (bit := none) (by simpa [atNext,Tape.cells] using fit)
      (by simp [atNext,seek_step]) (by simpa [atNext,Tape.move] using run)
  | cons b tail ih =>
    have ne := bits b (by simp)
    have rest := ih (b::past) (fun a h => bits a (by simp [h])) (by simp_all; omega)
      (by simpa [List.reverse_cons,List.append_assoc] using run)
    exact Emits.step (q' := 1) (w := b) (dir := .right) (bit := none) (by
      have len : (atNext past (b::tail)).cells = past.length+1+(tail.length+1) := by simp [atNext,Tape.cells]
      rw [len]; simp at fit; omega)
      (by simp [atNext,seek_step,ne]) rest

private def digitsOf (w : Word k) : List Digit := List.ofFn fun i => ⟨(w i).toNat,by cases w i <;> decide⟩

private theorem wordAt_digits (k x : Nat) :
    digitsOf (wordAt k x) = (digitsOf (BinaryWord.bits k x)).reverse := by
  apply List.ext_getElem
  · simp [digitsOf]
  · intro i a b
    apply Fin.ext
    simp [digitsOf,List.getElem_reverse,wordAt,BinaryWord.bits]

theorem reversedInput_run (δ : Transducer Q) (entry : Fin Q)
    (run : Emits δ space entry (wordTape (wordAt k x)) out) :
    Emits (reversedInput δ entry) space 0 (wordTape (BinaryWord.bits k x)) out := by
  let bits := digitsOf (BinaryWord.bits k x)
  have nonmark (b) (mem : b ∈ bits) : b ≠ 2 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    change (⟨((BinaryWord.bits k x) i).toNat,_⟩ : Digit) ≠ 2
    intro eq
    have e := congrArg Fin.val eq
    change ((BinaryWord.bits k x) i).toNat = 2 at e
    have := ((BinaryWord.bits k x) i).toNat_le; omega
  have bound : k+2 ≤ space := by
    have start : (wordTape (wordAt k x)).cells ≤ space := by cases run <;> assumption
    simp [wordTape,Tape.cells] at start; omega
  have reflectedRun := mirrored_run run entry
  change Emits _ _ _ ⟨digitsOf (wordAt k x)++[2],2,[]⟩ _ at reflectedRun
  rw [wordAt_digits] at reflectedRun
  have after := seek δ entry bits [2] nonmark (by simp [bits,digitsOf]; omega) reflectedRun
  exact Emits.step (bit := none) (by simp [wordTape,Tape.cells]; omega) rfl after

#print axioms reversedInput_run
end SharedDNF.TapeDecider

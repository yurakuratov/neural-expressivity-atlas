import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PointerBoundaries

/-! Identify the representative of each pointer from the raw heads read
at the representative itself. An assignment beginning with ones is
clipped at the circuit boundary, including in the last pointer. -/
namespace Threshold.Prefix.PointerSlots
open Routing (raw nextBoundary isNode countPrefix)

def stop (w : List Token) (n : Nat) := w.length-n
def pointerAt (w : List Token) (n p : Nat) := p<stop w n ∧ raw w p=.arg
def source (w : List Token) (n p : Nat) := min (stop w n) (nextBoundary w (p+1))-(p+1)
def owner (w : List Token) (p : Nat) := countPrefix w.length p (fun j => isNode (raw w j))-1

def origin (w : List Token) (n t : Nat) : Option Nat := do
  if stop w n≤t then none else
  let p ← previous w t (fun s => s != .one)
  if previous w t (fun s => s==.arg)=some p then some p else none

theorem segment (w : List Token) (n p : Nat) (hp : pointerAt w n p) :
    p+source w n p<stop w n ∧ p+source w n p<nextBoundary w (p+1) ∧
    ∀ t, p<t → t≤p+source w n p → raw w t=.one := by
  obtain ⟨bound,_⟩ := hp
  have stopFit : stop w n≤w.length := Nat.sub_le .. 
  have ⟨lo,_,inside,_⟩ := next_spec w (p+1) (by omega)
  unfold source
  exact ⟨by omega,by omega,fun t _ _ => inside t (by omega) (by omega)⟩

theorem origin_spec (w : List Token) (n t p : Nat) :
    origin w n t=some p ↔ pointerAt w n p ∧ p≤t ∧ t≤p+source w n p := by
  let arg := fun s : Token => s==.arg
  let boundary := fun s : Token => s != .one
  have stopFit : stop w n≤w.length := Nat.sub_le ..
  constructor
  · intro h
    have ht : t<stop w n := by
      apply Classical.byContradiction; intro hf
      simp [origin,show stop w n≤t by omega] at h
    simp only [origin,ite_eq_right (Nat.not_le_of_gt ht)] at h
    cases last : previous w t boundary with
    | none => change (previous w t boundary).bind _=some p at h; rw [last] at h; contradiction
    | some q =>
      change (previous w t boundary).bind _=some p at h; rw [last] at h
      change (if previous w t arg=some q then some q else none)=some p at h
      split at h
      next isArg =>
        obtain rfl := Option.some.inj h
        obtain ⟨hp,pt,val,_⟩ := (previous_spec w t arg q).1 isArg
        have tok : raw w q=.arg := beq_iff_eq.mp val
        have ptr : pointerAt w n q := ⟨by omega,tok⟩
        have great := ((previous_spec w t boundary q).1 last).2.2.2
        obtain ⟨beginAt,endAt,_,hit⟩ := next_spec w (q+1) (by omega)
        have strict : t<nextBoundary w (q+1) := by
          apply Nat.lt_of_not_ge; intro past
          have choose := great (nextBoundary w (q+1)) (by omega) past (by simpa [boundary] using hit (by omega))
          omega
        exact ⟨ptr,pt,by unfold source; omega⟩
      next => contradiction
  · rintro ⟨ptr,pt,tend⟩
    obtain ⟨before,_,inside⟩ := segment w n p ptr
    have tFit : t<w.length := by omega
    have max (j : Nat) (h : j≤t) (token : raw w j≠.one) : j≤p := by
      apply Nat.le_of_not_gt; intro less; exact token (inside _ less (by omega))
    have a : previous w t arg=some p := (previous_spec w t arg p).2
      ⟨by omega,pt,by simp [arg,ptr.2],fun j _ jt ok => max j jt (by change (raw w j==Token.arg)=true at ok; rw [beq_iff_eq.mp ok]; decide)⟩
    have b : previous w t boundary=some p := (previous_spec w t boundary p).2
      ⟨by omega,pt,by simp [boundary,ptr.2],fun j _ jt ok => max j jt (by simpa [boundary] using ok)⟩
    change (if stop w n≤t then none else (previous w t boundary).bind _) =some p
    rw [ite_eq_right (by omega),b]
    change (if previous w t arg=some p then some p else none)=some p
    rw [ite_eq_left a]

theorem rank_same (w : List Token) (n t p : Nat) (recovered : origin w n t=some p) :
    owner w t=owner w p := by
  obtain ⟨ptr,pt,last⟩ := (origin_spec w n t p).1 recovered
  obtain ⟨fit,_,ones⟩ := segment w n p ptr
  have st : stop w n≤w.length := Nat.sub_le ..
  unfold owner
  rw [Routing.prefix_correct (by omega : t≤w.length),Routing.prefix_correct (by omega : p≤w.length)]
  congr 1
  rw [show t=p+(t-p) by omega,List.range_add,List.countP_append]
  suffices h : ((List.range (t-p)).map (p+·)).countP (fun j => isNode (raw w j))=0 by rw [h,Nat.add_zero]
  apply List.countP_eq_zero.mpr
  intro j m
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
  have lt := List.mem_range.mp hk
  cases k with
  | zero => simp [ptr.2,isNode]
  | succ k => simp [ones (p+(k+1)) (by omega) (by omega),isNode]

def localSource (w : List Token) (n t p : Nat) := min (stop w n) (nextBoundary w (t+1))-(p+1)

theorem local_source (w : List Token) (n t p : Nat) (found : origin w n t=some p) :
    localSource w n t p=source w n p := by
  obtain ⟨ptr,pt,bound⟩ := (origin_spec w n t p).1 found
  obtain ⟨lo,hi,_⟩ := segment w n p ptr
  have st : stop w n≤w.length := Nat.sub_le ..
  rw [localSource,source,same_end w (p+1) (t+1) (by omega) (by omega) (by omega)]

def slotFor (w : List Token) (n p : Nat) := representative (AdviceGrid.bits w.length) p (source w n p)

def rawRequest (w : List Token) (t : Nat) :=
  if raw w t=.arg then 0 else window (AdviceGrid.bits w.length) t

theorem slot_correct (w : List Token) (n p : Nat) (ptr : pointerAt w n p) :
    let t := slotFor w n p
    let j := source w n p
    origin w n t=some p ∧ rawRequest w t≤j ∧ j<rawRequest w t+AdviceGrid.bits w.length := by
  let t := slotFor w n p
  let j := source w n p
  have ⟨stopFit,_,ones⟩ := segment w n p ptr
  have st : stop w n≤w.length := Nat.sub_le ..
  have ⟨lower,upper,lo,hi⟩ := representative_spec (AdviceGrid.bits w.length) p j w.length rfl (by dsimp [j]; omega)
  change p≤t at lower
  change t≤p+j at upper
  have req : rawRequest w t=request (AdviceGrid.bits w.length) p t := by
    by_cases eq : t=p
    · simp [rawRequest,request,eq,ptr.2]
    · have bit := ones t (by omega) upper
      simp [rawRequest,request,bit,eq]
  exact ⟨(origin_spec w n t p).2 ⟨ptr,lower,upper⟩,req ▸ lo,req ▸ hi⟩

#print axioms origin_spec
#print axioms slot_correct
end Threshold.Prefix.PointerSlots

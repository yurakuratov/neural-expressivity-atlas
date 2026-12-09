import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.AssignmentWindow

/-! The digit positions of a long unary pointer supply space to look up
its assignment bit in the first layer. Each position requests one fixed
window of inputs. The first matching position in a pointer represents it.
A short pointer uses its ampersand and the window starting at zero. -/
namespace Threshold.Prefix.PointerSlots
open AdviceGrid (bits)

def level (W j : Nat) := (j/W).log2
def span (W j : Nat) := W*2^(level W j)
def residue (W j : Nat) := W*(j/W-2^(level W j))+level W j

/-- The source window assigned to position t, independent of the input. -/
def window (W t : Nat) :=
  let lanes := 2^(t%W)
  W*(lanes+(t/W)%lanes)

def firstResidue (start period r : Nat) :=
  let a := period*(start/period)+r
  if start≤a then a else a+period

theorem first_spec (start P r : Nat) (fit : r<P) :
    let t := firstResidue start P r
    start≤t ∧ t<start+P ∧ t%P=r := by
  let a := P*(start/P)+r
  have form := Nat.div_add_mod start P
  have small := Nat.mod_lt start (by omega : 0<P)
  have modA : a%P=r := by simp [a,Nat.mod_eq_of_lt fit]
  by_cases h : start≤a
  · have eq : firstResidue start P r=a := ite_eq_left h
    rw [eq]; exact ⟨h,by dsimp [a] at *; omega,modA⟩
  · have eq : firstResidue start P r=a+P := ite_eq_right h
    rw [eq]; exact ⟨by dsimp [a] at *; omega,by omega,by simp [modA]⟩

theorem first_unique (lo : start≤t) (hi : t<start+P) (fit : r<P) (eq : t%P=r) :
    t=firstResidue start P r := by
  have spec := first_spec start P r fit
  let z := firstResidue start P r
  change start≤z ∧ z<start+P ∧ z%P=r at spec
  have a := Nat.div_add_mod t P
  have b := Nat.div_add_mod z P
  rcases Nat.lt_trichotomy (t/P) (z/P) with h|h|h
  · have d := Nat.mul_le_mul_left P h; rw [Nat.mul_succ] at d; omega
  · rw [h] at a; omega
  · have d := Nat.mul_le_mul_left P h; rw [Nat.mul_succ] at d; omega

theorem allocation (large : W≤j) (size : j≤N) (width : W=bits N) :
    0<span W j ∧ span W j≤j ∧ residue W j<span W j := by
  have pos : 0<W := width ▸ Nat.zero_lt_succ _
  have qpos := Nat.div_pos large pos
  let q := j/W
  let lanes := 2^(level W j)
  have low : lanes≤q := Nat.log2_self_le (Nat.ne_of_gt qpos)
  have high : q<2*lanes := by simpa [q,lanes,level,Nat.pow_succ,Nat.mul_comm 2] using (Nat.lt_log2_self (n:=q))
  have lev : level W j<W := by
    have mon := (Nat.le_log2 (by omega : N≠0)).mpr (Nat.le_trans low (Nat.le_trans (Nat.div_le_self j W) size))
    calc level W j < N.log2+1 := Nat.lt_succ_of_le mon
         _ = W := width.symm
  have count := Nat.mul_le_mul_left W low
  have full := Nat.div_add_mod j W
  have endSlot := Nat.mul_le_mul_left W (show (q-lanes)+1≤lanes by omega)
  rw [Nat.mul_succ] at endSlot
  change 0<W*lanes ∧ W*lanes≤j ∧ W*(q-lanes)+level W j<W*lanes
  exact ⟨Nat.mul_pos pos (Nat.two_pow_pos _),by change W*q+j%W=j at full; omega,by omega⟩

theorem window_of_residue (large : W≤j) (size : j≤N) (width : W=bits N)
    (whereAt : t%(span W j)=residue W j) :
    window W t=W*(j/W) := by
  have pos : 0<W := width ▸ Nat.zero_lt_succ _
  let l := level W j
  let lanes := 2^l
  have low : lanes≤j/W := Nat.log2_self_le (Nat.ne_of_gt (Nat.div_pos large pos))
  have lev : l<W := by
    have mon := (Nat.le_log2 (by omega : N≠0)).mpr (Nat.le_trans low (Nat.le_trans (Nat.div_le_self j W) size))
    change l<W
    calc l < N.log2+1 := Nat.lt_succ_of_le mon
         _ = W := width.symm
  have rem := congrArg (·%W) whereAt
  change t%(W*lanes)%W=(W*(j/W-lanes)+l)%W at rem
  rw [Nat.mod_mul_right_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt lev] at rem
  have div := congrArg (·/W) whereAt
  change t%(W*lanes)/W=(W*(j/W-lanes)+l)/W at div
  rw [Nat.mod_mul_right_div_self,Nat.mul_add_div pos,Nat.div_eq_of_lt lev,Nat.add_zero] at div
  change W*(2^(t%W)+(t/W)%2^(t%W))=_
  rw [rem]; change W*(lanes+(t/W)%lanes)=_; rw [div,Nat.add_sub_of_le low]

/-- One representative in the literal interval p..p+j of the pointer
& followed by j ones. Its window includes exactly the requested source. -/
def representative (W p j : Nat) := if j<W then p else firstResidue (p+1) (span W j) (residue W j)
def request (W p t : Nat) := if t=p then 0 else window W t

theorem representative_spec (W p j N : Nat) (width : W=bits N) (size : j≤N) :
    let t := representative W p j
    let u := request W p t
    p≤t ∧ t≤p+j ∧ u≤j ∧ j<u+W := by
  unfold representative
  split
  next h => simp [request,h]
  next h =>
    have ⟨_,cover,fit⟩ := allocation (by omega : W≤j) size width
    have loc := first_spec (p+1) _ _ fit
    let t := firstResidue (p+1) (span W j) (residue W j)
    change p+1≤t ∧ t<p+1+span W j ∧ t%span W j=residue W j at loc
    change p≤t ∧ t≤p+j ∧ request W p t≤j ∧ j<request W p t+W
    rw [request,ite_eq_right (by omega),window_of_residue (by omega) size width loc.2.2]
    have := Nat.div_add_mod j W
    have := Nat.mod_lt j (show 0<W from width ▸ Nat.zero_lt_succ _)
    omega

/-- A first-layer position can cap the exponent at W−1 to compute its
window using O(log N) bits even if its window begins beyond the input. -/
theorem window_bound (N t : Nat) :
    window (bits N) t≤2*(bits N)*(2^(bits N)) := by
  let W := bits N
  have lm := Nat.mod_lt t (show 0<W from Nat.zero_lt_succ _)
  have a := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt lm)
  have b := Nat.mod_lt (t/W) (Nat.two_pow_pos (t%W))
  have total := Nat.mul_le_mul_left W (show 2^(t%W)+(t/W)%2^(t%W)≤2^W+2^W by omega)
  simp only [window,Nat.mul_add,Nat.two_mul,Nat.add_mul] at *
  exact total

#print axioms representative_spec
#print axioms first_unique
#print axioms window_bound
end Threshold.Prefix.PointerSlots

import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.PointerFieldPrograms

/-! The Boolean output of a representative token as a bounded register
expression in its decoded heads. The twelve window results are multiplexed
by fixed selectors; no new attention query is made by the activation. -/
namespace Threshold.Prefix.PointerPrograms
open Threshold.Layout (Shape)
open AdviceGrid.Local (sub div rem power wholeExpr)
open AdviceGrid (bits)
open PositionAttention (precision limit)
open BoundaryAttention (WindowHeads observeWindow biasIndex collect packed)
open PointerSlots
open FloatAddition (GridFloat)

private def parityExpr (N c : Shape α) := div (sub (N+1) c) 2

def biasExpr (N n c : Shape α) :=
  minimum (sub (sub (4+2*sub (parityExpr N c) (parityExpr n c)) (sub N n)) 3) 2

theorem bias_expr (N n c : Shape α) (v : α → Nat) :
    (biasExpr N n c).value v=(biasIndex (N.value v) (n.value v) (c.value v)).val := by
  simp [biasExpr,biasIndex,parityExpr,BoundaryAttention.biasFor,BoundaryAttention.controlMass,
    BoundaryAttention.parityCount,Nat.min_def]

def selectThree (i : Shape α) (bank : Fin 3 → Shape α) :=
  whenEq i 0 (bank 0) (whenEq i 1 (bank 1) (bank 2))

theorem select_three (idx : Fin 3) (i : Shape α) (bank : Fin 3 → Shape α) (v : α → Nat)
    (hi : i.value v=idx.val) :
    (selectThree i bank).value v=(bank idx).value v := by
  obtain ⟨k,h⟩ := idx
  have casesK : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases casesK with rfl|rfl|rfl <;> simp [selectThree,hi] <;> rfl

def windowFields (N n E : Shape α) (bank : Fin 2 → Fin 3 → Bool → Shape α) :=
  let half (c : Fin 2) :=
    let i := biasExpr N n (.lit c.val)
    wholeExpr E 0 (selectThree i (fun t => bank c t true)) (selectThree i (fun t => bank c t false))
  half 0+half 1

theorem window_fields (N n E : Shape α) (bank : Fin 2 → Fin 3 → Bool → Shape α) (v : α → Nat)
    (values : Fin 2 → Fin 3 → GridFloat)
    (ports : ∀ c t, (bank c t false).value v=(values c t).mantissa.toNat ∧
      (bank c t true).value v=(values c t).exponentOffset)
    (fit : ∀ c : Fin 2, AdviceGrid.unscale 0 (values c (biasIndex (N.value v) (n.value v) c.val))≤E.value v) :
    (windowFields N n E bank).value v=collect (N.value v) (n.value v) values := by
  let pick (c : Fin 2) := biasIndex (N.value v) (n.value v) c.val
  have x (c : Fin 2) (e : Bool) :
      (selectThree (biasExpr N n (.lit c.val)) (fun t => bank c t e)).value v=(bank c (pick c) e).value v :=
    select_three _ _ _ _ (bias_expr ..)
  have half (c : Fin 2) :
      (wholeExpr E 0 (selectThree (biasExpr N n (.lit c.val)) (fun t => bank c t true))
        (selectThree (biasExpr N n (.lit c.val)) (fun t => bank c t false))).value v=
        AdviceGrid.unscale 0 (values c (pick c)) :=
    AdviceGrid.Local.unscaleExpr_spec _ _ _ _ v _ _ rfl ((x c true).trans (ports ..).2)
      ((x c false).trans (ports ..).1) (fit c)
  unfold windowFields collect
  simp only [Shape.value_add,half,pick]

theorem selected_fits (w : List Token) (layout : BoundaryAttention.InputLayout w n) (long : 2≤w.length)
    (u : Nat) (c : Fin 2) :
    let N := w.length
    let i := biasIndex N n c.val
    AdviceGrid.unscale 0 (BoundaryAttention.tailHead w u (3+i.val) c.val)≤limit (precision N) := by
  intro N i
  have leN : n≤N := by have := layout.1; dsimp only [N]; omega
  have bias := BoundaryAttention.bias_range leN c.isLt
  have idx : 3+i.val=BoundaryAttention.biasFor N n c.val := by dsimp only [i,biasIndex]; omega
  rw [idx,AdviceGrid.unscale_value,BoundaryAttention.tail_value w layout long u c.val c.isLt]
  simp only [Int.toNat_natCast,Nat.pow_zero,Nat.div_one]
  have term (j : Nat) : BoundaryAttention.dataValue w j≤2^(bits N) := by
    have p := Nat.mod_lt j (show 0<bits N from Nat.zero_lt_succ _)
    unfold BoundaryAttention.dataValue
    split
    · exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt p)
    · exact Nat.zero_le _
  have sum (xs : List Nat) : (xs.map (fun j => if j%2≠c.val ∧ N-n+u≤j then BoundaryAttention.dataValue w j else 0)).sum≤xs.length*2^(bits N) := by
    induction xs with
    | nil => simp
    | cons a xs ih => have := term a; simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; split <;> omega
  have total := sum (List.range N)
  simp only [List.length_range] at total
  have bound := (BoundaryAttention.size_bounds N).2.1
  unfold limit FloatAddition.signedLimit
  change BoundaryAttention.suffixSum w (N-n+u) c.val≤2^(precision N+2-1)-1
  rw [show precision N+2-1=precision N+1 by omega]
  exact Nat.le_trans total (by omega)

/-- Absent left delimiters are encoded by N, an impossible token index. -/
def activeExpr (N n W t out owner prevArg prevNon next mask : Shape α) :=
  let stop := sub N n
  let src := sub (minimum stop next) (prevNon+1)
  let result := Shape.bit mask (rem (stop+src) W)
  whenLE stop t 0 (whenLE N prevNon 0 (whenEq prevArg prevNon
    (whenEq t (repExpr W prevNon src) (whenEq owner out (whenLE n src 0 result) 0) 0) 0))

theorem active_expr (N n W t out own a p next mask : Shape α) (v : α → Nat)
    (w : List Token) (inputs output pos : Nat)
    (hn : N.value v=w.length) (hcount : n.value v=inputs) (hw : W.value v=bits w.length)
    (ht : t.value v=pos) (ho : out.value v=output) (how : own.value v=owner w pos)
    (ha : a.value v=(previous w pos (fun s => s==.arg)).getD w.length)
    (hp : p.value v=(previous w pos (fun s => s != .one)).getD w.length)
    (hnext : next.value v=Routing.nextBoundary w (pos+1))
    (hm : 0<inputs → mask.value v=packed w.length inputs (observeWindow w (rawRequest w pos))) :
    (activeExpr N n W t out own a p next mask).value v=(active w inputs output pos).toNat := by
  simp only [activeExpr,value_le,value_eq,value_sub,rep_expr,Shape.value_add,
    value_bit,value_rem,hn,hcount,hw,ht,ho,how,ha,hp,hnext]
  simp only [←Nat.min_def]
  change (if stop w inputs≤pos then _ else _)=_
  by_cases after : stop w inputs≤pos
  · simp [active,pick,origin,after]
  rw [ite_eq_right after]
  cases non : previous w pos (fun s => s != .one) with
  | none => simp [active,pick,origin,after,non]
  | some q =>
    have fit := ((previous_spec ..).1 non).1
    have test : ¬w.length≤q := Nat.not_le.mpr fit
    simp only [Option.getD_some,test,ite_false]
    cases arg : previous w pos (fun s => s==.arg) with
    | none => simp [active,pick,origin,after,non,arg,Nat.ne_of_gt fit]
    | some k =>
      by_cases eq : k=q
      · subst k
        simp only [Option.getD_some,ite_true]
        change (if pos=representative (bits w.length) q (localSource w inputs pos q) then _ else _)=_
        by_cases isRep : pos=representative (bits w.length) q (localSource w inputs pos q)
        · rw [ite_eq_left isRep]
          have orig : origin w inputs pos=some q := by simp [origin,after,non,arg]
          have chosen : pick w inputs pos=some q := by
            unfold pick; rw [orig]
            change (if pos=_ then some q else none)=_
            exact ite_eq_left isRep
          simp only [active,chosen]
          by_cases owns : owner w pos=output
          · by_cases small : localSource w inputs pos q<inputs
            · have valid := hm (Nat.zero_lt_of_lt small)
              change (if owner w pos=output then (if inputs≤localSource w inputs pos q then 0 else _) else 0)=_
              simp only [owns,small,Nat.not_le.mpr small,ite_true,ite_false,valid,and_self,decide_true,Bool.true_and]
              rfl
            · change (if owner w pos=output then (if inputs≤localSource w inputs pos q then 0 else _) else 0)=_
              simp [owns,small,Nat.le_of_not_gt small]
          · simp [owns]
        · simp [active,pick,origin,non,arg,after,isRep]
      · simp [active,pick,origin,after,non,arg,eq]

#print axioms active_expr
#print axioms window_fields
end Threshold.Prefix.PointerPrograms

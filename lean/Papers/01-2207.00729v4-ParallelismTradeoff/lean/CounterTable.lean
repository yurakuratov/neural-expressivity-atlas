import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.CounterBlocks

/-! Materialize the finite control once for executing generated machines.
The flat instruction sequence agrees at every label with the assembler
used in the cell-level simulation proof. -/
namespace SharedDNF.UniformDNF.Controller.CounterMachine

structure Table (Q R : Nat) where
  entry : Fin Q
  rows : List (Instruction Q R)

def Block.table (b : Block R) (loc : Fin b.size → Fin Q) (ret : Fin Q) : Table Q R :=
  match b with
  | .skip => ⟨ret, []⟩
  | .inc r => ⟨loc 0, [.inc r ret]⟩
  | .emit t => ⟨loc 0, [.emit t ret]⟩
  | .seq a b =>
    let leftSize := a.size
    let y := b.table (fun i => loc (Fin.natAdd leftSize i)) ret
    let x := a.table (fun i => loc (i.castAdd b.size)) y.entry
    ⟨x.entry, x.rows ++ y.rows⟩
  | .branch t a b =>
    let leftSize := a.size
    let x := a.table (fun i => loc (i.castAdd b.size).succ) ret
    let y := b.table (fun i => loc (Fin.natAdd leftSize i).succ) ret
    ⟨loc 0, t.instr x.entry y.entry :: (x.rows ++ y.rows)⟩
  | .loop t a =>
    let x := a.table (fun i => loc i.succ) (loc 0)
    ⟨loc 0, t.instr x.entry ret :: x.rows⟩

private theorem ofFn_split (f : Fin m → α) (g : Fin n → α) :
    List.ofFn (Fin.addCases f g) = List.ofFn f ++ List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have bound : i < m+n := by simpa using hi
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split
    · rename_i h
      have eq : (⟨i,bound⟩ : Fin (m+n)) = (⟨i,h⟩ : Fin m).castAdd n := rfl
      rw [eq, Fin.addCases_left]
    · rename_i h
      have eq : (⟨i,bound⟩ : Fin (m+n)) = Fin.natAdd m (⟨i-m,by omega⟩ : Fin n) := Fin.ext (by dsimp; omega)
      rw [eq, Fin.addCases_right]

theorem table_correct (b : Block R) (loc : Fin b.size → Fin Q) (ret : Fin Q) :
    (b.table loc ret).entry = (b.asm loc ret).entry ∧
    (b.table loc ret).rows = List.ofFn (b.asm loc ret).code := by
  induction b generalizing ret with
  | skip => exact ⟨rfl,rfl⟩
  | inc => exact ⟨rfl,rfl⟩
  | emit => exact ⟨rfl,rfl⟩
  | seq a b ia ib =>
    simp only [Block.table, Block.asm, ofFn_split, (ib _ _).1, (ib _ _).2, (ia _ _).1, (ia _ _).2, and_self]
  | branch t a b ia ib =>
    simp only [Block.table, Block.asm, List.ofFn_succ, Fin.cases_zero, Fin.cases_succ, ofFn_split,
      (ia _ _).1, (ib _ _).1, (ia _ _).2, (ib _ _).2, and_self]
  | loop t a ih =>
    simp only [Block.table, Block.asm, List.ofFn_succ, Fin.cases_zero, Fin.cases_succ, (ih _ _).1, (ih _ _).2, and_self]

def Block.instructions (b : Block R) : Array (Instruction (b.size+1) R) :=
  (.halt :: (b.table Fin.succ 0).rows).toArray

theorem instructions_get (b : Block R) (i : Fin (b.size+1)) : b.instructions[i.val]? = some (b.program i) := by
  simp only [Block.instructions, List.getElem?_toArray, (table_correct b Fin.succ 0).2]
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [Block.program, j.isLt]

/-- Index a materialized table. Every reachable label lies in the array. -/
def Block.tableProgram (b : Block R) : Program (b.size+1) R :=
  let rows := b.instructions
  fun i => rows[i.val]?.getD .halt

theorem tableProgram_eq (b : Block R) : b.tableProgram = b.program := by
  funext i; simp [Block.tableProgram, instructions_get]

#print axioms instructions_get
end SharedDNF.UniformDNF.Controller.CounterMachine

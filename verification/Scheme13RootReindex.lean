import verification.Scheme13LabelResidue

/-! Pass from the common vector notation to a finite set of distinct
pairs (auxiliary modulus, residue), each with one signed coefficient. -/
namespace Erdos287.Scheme13RootReindex
open Finset Filter Topology Real Scheme13VectorWeight Scheme13LabelResidue
open Scheme11Grouped Scheme13RootSum Scheme13GroupLabels Scheme13Mertens Scheme13Decompose
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*} {A : ι → ℕ} {P X a t : ℕ} {i j : ι} {β α D : ℝ}
  {f : ℕ → ℝ} {V : Finset (ℕ × ℕ)} {g : (ℕ × ℕ) → ℝ}

def block (A : ι → ℕ) (i j : ι) (P X : ℕ) (V : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → ℝ)
    (L : ℝ) (f : ℕ → ℝ) :=
  ∑ w ∈ V, g w * ∑ t ∈ Icc 1 ⌊L⌋₊, f t * Delta A i j P X w t

def GoodRoots (A : ι → ℕ) (i j : ι) (P X : ℕ) (α : ℝ)
    (V : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → ℝ) :=
  ∀ w ∈ V, Root A i j P w ∧ (w.1:ℝ) ≤ level α X ∧ |g w| ≤ (w.1.divisors.card:ℝ)^2

def MainWeight (L : ℝ) (f : ℕ → ℝ) :=
  (∀ t, f t ≠ 0 → Squarefree t ∧ (t:ℝ) ≤ L) ∧ EverySplit L f

def Bound (A : ι → ℕ) (i j : ι) (P : ℕ) (β α : ℝ) (a X : ℕ) : Prop :=
  ∀ (V : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → ℝ) (f : ℕ → ℝ), GoodRoots A i j P X α V g →
    MainWeight (level β X) f → |block A i j P X V g (level β X) f| ≤ (X:ℝ)/(log X)^a

theorem extend {L : ℝ} (h : D ≤ L) (hf : ∀ t, f t ≠ 0 → Squarefree t ∧ (t:ℝ) ≤ D)
    (F : ℕ → ℝ) :
    (∑ t ∈ Icc 1 ⌊D⌋₊, f t * F t) = ∑ t ∈ Icc 1 ⌊L⌋₊, f t * F t := by
  refine sum_subset (Icc_subset_Icc_right (Nat.floor_mono h)) ?_
  intro t ht ne
  have z : f t = 0 := by
    by_contra nz
    exact ne (mem_Icc.mpr ⟨(mem_Icc.mp ht).1,Nat.le_floor (hf t nz).2⟩)
  rw [z,zero_mul]

theorem reindex [Fintype ι] [DecidableEq ι] (s : System A P) (h : Bound A i j P β α a X) :
    RootBound A i j P β α a X := by
  intro U c D f hu _ hd hf he
  let k := key A i P
  have inj : Set.InjOn k ↑U := fun _ hv _ hw e =>
    unique_label s (hu _ hv).1 (hu _ hw).1 e
  let g := fun w => if hw : ∃ v ∈ U, k v = w then c (Classical.choose hw) else 0
  have eq (v : ι → ℕ) (hv : v ∈ U) : g (k v) = c v := by
    have ex : ∃ l ∈ U, k l = k v := ⟨v,hv,rfl⟩
    have x := Classical.choose_spec ex
    dsimp only [g]
    rw [dif_pos ex,inj x.1 hv x.2]
  have ok : GoodRoots A i j P X α (U.image k) g := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    rw [eq v hv]
    exact ⟨root s (hu v hv).1,(hu v hv).2⟩
  have good : MainWeight (level β X) f :=
    ⟨fun t hn => ⟨(hf t hn).1,(hf t hn).2.trans hd⟩,he⟩
  have b := h (U.image k) g f ok good
  refine le_trans (le_of_eq (congrArg abs ?_)) b
  rw [block,sum_image inj,total]
  refine sum_congr rfl fun v hv => ?_
  rw [eq v hv]
  congr 1
  simp_rw [identity s (hu v hv).1]
  exact extend hd hf _

end
end Erdos287.Scheme13RootReindex

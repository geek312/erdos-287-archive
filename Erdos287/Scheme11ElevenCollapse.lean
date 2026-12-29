import Erdos287.Scheme11SingleCells
import Erdos287.Scheme11Rows
import Erdos287.Scheme10Signed

/-! Construct all three finite progression transforms on an actual eleven-row
array, with a modulus bound, for arbitrary Selberg coefficients. -/
namespace Erdos287.Scheme11Eleven
open Finset Filter Erdos287GapTheory.AffineSieve LocalModel
open Scheme7 Scheme10Sieve Scheme11Grouped Scheme11Rows
open Scheme10Far (Expansion RosserCut)
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → ℕ} {P T L U : ℕ}

def Fits (red : Bool) (B : ℕ) (F : (ℕ → ℝ) → ℝ) (E : Expansion) :=
  Good red E ∧ (∀ t ∈ E.rows, E.modulus t ≤ B) ∧ ∀ h, F h = E.eval h

theorem mass_rows (s : System A P) (l : (ι → ℕ) → ℝ) (ht : 0 < T)
    (hl : 0 < L) (hu : L ≤ U) :
    ∃ E, Fits false (P*T^2) (fun f =>
      ∑ n ∈ Icc L U, presieve P n * weight A (support T P) l n * f n) E := by
  let S := support (ι:=ι) T P
  have pos := s.pos
  let f := fun v : (ι → ℕ) × (ι → ℕ) => Scheme11Single.row A v.1 v.2 P L U
  have hf : ∀ v ∈ S ×ˢ S, Cell false (P*T^2) (f v) := by
    rintro ⟨d,e⟩ h
    obtain ⟨hd,he⟩ := mem_product.mp h
    obtain ⟨yes,no⟩ := Scheme11Single.mass_transform s hd he
    by_cases ok : compatible (lcms d e)
    · obtain ⟨r,hr,eq⟩ := yes ok
      refine .inr ⟨_,Nat.mul_le_mul_left P (modulus_specs (v:=(d,e)) hd he ok).2.1,
        r,hr,by simp,L-1,U,by omega,fun g => ?_⟩
      have e' : Icc L U = Ioc (L-1) U := by ext; simp; omega
      exact (eq L U g).trans (by rw [e']; exact interval_row hr (by omega) g)
    · exact .inl (no ok L U)
  obtain ⟨E,a,b,c⟩ := combine _ (by positivity : 0 < P*T^2) (fun v => l v.1*l v.2) f hf
  refine ⟨E,a,b,fun g => ?_⟩
  dsimp only
  rw [Scheme11Single.transform_identity,← c,sum_product]

theorem one_rows (s : System A P) (l : (ι → ℕ) → ℝ) (ht : 0 < T)
    (hu : L ≤ U) (i : ι) :
    ∃ E, Fits true (A i*(P*T^2)) (fun f =>
      ∑ n ∈ Icc L U, presieve P n * weight A (marked T P i i) l n * f (form A i n)) E := by
  let S := marked T P i i
  have pos := s.pos
  have ai := s.slope i
  let f := fun (v : (ι → ℕ) × (ι → ℕ)) (h : ℕ → ℝ) =>
    Scheme11Single.row A v.1 v.2 P L U (fun n => h (form A i n))
  have hf : ∀ v ∈ S ×ˢ S, Cell true (A i*(P*T^2)) (f v) := by
    rintro ⟨d,e⟩ h
    obtain ⟨a,b⟩ := mem_product.mp h
    obtain ⟨hd,x,_⟩ := mem_filter.mp a
    obtain ⟨he,y,_⟩ := mem_filter.mp b
    have heq : lcms d e i = 1 := by simp only [lcms]; exact Nat.lcm_eq_one_iff.mpr ⟨x,y⟩
    obtain ⟨yes,no⟩ := Scheme11Single.single_transform s hd he heq
    by_cases ok : compatible (lcms d e)
    · obtain ⟨r,hr,hc,eq⟩ := yes ok
      have u := (Nat.mul_le_mul_left (A i) hu).trans (Nat.le_succ _)
      exact .inr ⟨_,Nat.mul_le_mul_left _ (Nat.mul_le_mul_left P
        (modulus_specs (v:=(d,e)) hd he ok).2.1),r,hr,fun _ => hc,_,_,u,
        fun g => (eq L U g).trans (interval_row hr u g)⟩
    · exact .inl fun _ => no ok L U _
  obtain ⟨E,a,b,c⟩ := combine _ (by positivity : 0 < A i*(P*T^2)) (fun v => l v.1*l v.2) f hf
  refine ⟨E,a,b,fun g => ?_⟩
  dsimp only
  rw [Scheme11Single.transform_identity A l S P L U (fun n => g (form A i n)),← c,sum_product]

theorem pair_rows (s : System A P) (l : (ι → ℕ) → ℝ) (ht : 0 < T)
    (hu : L ≤ U) {i j : ι} (ne : i ≠ j) (R : RosserCut) :
    ∃ E, Fits true (A i*(P*(T^2*⌊R.D⌋₊))) (fun f =>
      ∑ n ∈ Icc L U, presieve P n * weight A (marked T P i j) l n *
        R.sift (form A j n) * f (form A i n)) E := by
  let S := marked T P i j
  let Q := Icc 1 ⌊R.D⌋₊
  have pos := s.pos
  have ai := s.slope i
  have rd : 0 < ⌊R.D⌋₊ := Nat.one_le_floor_iff _ |>.mpr R.level.le
  let f := fun v : (ι → ℕ) × ((ι → ℕ) × ℕ) => row A v.1 v.2.1 i j P v.2.2 L U
  have hf : ∀ v ∈ S ×ˢ (S ×ˢ Q), Cell true (A i*(P*(T^2*⌊R.D⌋₊))) (f v) := by
    rintro ⟨d,e,t⟩ h
    obtain ⟨a,b⟩ := mem_product.mp h
    obtain ⟨b',t'⟩ := mem_product.mp b
    obtain ⟨hd,x,x'⟩ := mem_filter.mp a
    obtain ⟨he,y,y'⟩ := mem_filter.mp b'
    have heq : lcms d e i = 1 := by simp only [lcms]; exact Nat.lcm_eq_one_iff.mpr ⟨x,y⟩
    have heq' : lcms d e j = 1 := by simp only [lcms]; exact Nat.lcm_eq_one_iff.mpr ⟨x',y'⟩
    obtain ⟨yes,no⟩ := row_transform s hd he ne heq heq' (mem_Icc.mp t').1
    by_cases ok : allowed d e P t
    · obtain ⟨r,hr,hc,eq⟩ := yes ok
      have u := (Nat.mul_le_mul_left (A i) hu).trans (Nat.le_succ _)
      exact .inr ⟨_,modulus_budget hd he ok R t' (A i),r,hr,fun _ => hc,_,_,u,
        fun g => (eq L U g).trans (interval_row hr u g)⟩
    · exact .inl (no ok L U)
  obtain ⟨E,a,b,c⟩ := combine _ (by positivity : 0 < A i*(P*(T^2*⌊R.D⌋₊)))
    (fun v => l v.1*l v.2.1*coeff R v.2.2) f hf
  refine ⟨E,a,b,fun g => ?_⟩
  dsimp only
  rw [transform_identity,← c,sum_product]
  simp only [sum_product,transform,f,S,Q]

end
end Erdos287.Scheme11Eleven

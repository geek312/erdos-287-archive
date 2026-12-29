import Erdos287.Scheme11ElevenCollapse

/-! Uniform explicit costs at both ends of every affine progression. -/
namespace Erdos287.Scheme11ExplicitRows
open Finset Erdos287GapTheory.AffineSieve LocalModel
open Scheme11Grouped Scheme11Rows Chen.LinearSieve
open Scheme10Far (Expansion RosserCut)
open scoped Classical
noncomputable section

def Slice (Q x y : ℕ) (f : (ℕ → ℝ) → ℝ) : Prop :=
  (∀ h, f h = 0) ∨ ∃ q ≤ Q, ∃ r < q, r.Coprime q ∧
    ∀ h, f h = term q r y h - term q r x h

def costCap (C B : ℝ) (n Q y : ℕ) :=
  (n:ℝ) * 2 * (B * (C * Real.sqrt y * Real.log ((Q:ℝ)*y)^2))

def Budget (x y Q n : ℕ) (B : ℝ) (f : (ℕ → ℝ) → ℝ) (E : Expansion) : Prop :=
  E.valid x ∧ (∀ h, f h = E.eval h) ∧
    ∀ C : ℝ, 0 ≤ C → E.cost C ≤ costCap C B n Q y

theorem collect {α : Type*} (S : Finset α) {Q x y : ℕ} {B : ℝ} (hp : 0 < Q)
    (hx : 0 < x) (hy : x ≤ y) (hb : 0 ≤ B)
    (c : α → ℝ) (f : α → (ℕ → ℝ) → ℝ) (hc : ∀ i ∈ S, |c i| ≤ B)
    (hf : ∀ i ∈ S, Slice Q x y (f i)) :
    ∃ E, Budget x y Q S.card B (fun h => ∑ i ∈ S, c i * f i h) E := by
  have h (i : ↥S) : ∃ R : Bool → Atom true,
      (∀ b, (R b).m ≤ Q ∧ x ≤ (R b).x ∧ (R b).x ≤ y ∧ |(R b).c| ≤ B) ∧
      ∀ h, c i * f i h = ∑ b, (R b).c * term (R b).m (R b).a (R b).x h := by
    rcases hf _ i.property with z|⟨q,l,r,hr,u,e⟩
    · refine ⟨fun _ => ⟨1,0,x,0,by decide,by intros; decide⟩,
        fun _ => ⟨hp,le_rfl,hy,by simpa using hb⟩,fun h => ?_⟩
      simp [z]
    · refine ⟨fun j => ⟨q,r,if j then y else x,if j then c i else -(c i),hr,fun _ => u⟩,
        ?_,fun h => ?_⟩
      · intro b; cases b <;> simp [l,hy,hc i i.property]
      · rw [e,Fintype.sum_bool]; simp; ring
  choose R hR eq using h
  let A (p : ↥S × Bool) := R p.1 p.2
  let E := packed A
  have caps (t) (ht : t ∈ E.rows) :
      E.modulus t ≤ Q ∧ x ≤ E.bound t ∧ E.bound t ≤ y ∧ |E.coef t| ≤ B := by
    have lt : t < Fintype.card (↥S × Bool) := mem_range.mp ht
    simp only [E,packed,dif_pos lt,A]
    exact hR _ _
  have v := valid (packed_good A)
  refine ⟨E,fun t ht => ⟨(caps t ht).2.1,(v t ht).2⟩,fun h => ?_,fun C hC => ?_⟩
  · dsimp only [E]
    rw [packed_eval,Fintype.sum_prod_type,← Finset.sum_coe_sort]
    exact sum_congr rfl fun i _ => eq i h
  · have card : E.rows.card = S.card * 2 := by simp [E,packed]
    unfold Expansion.cost
    refine (sum_le_card_nsmul _ _ (B * (C * Real.sqrt y * Real.log ((Q:ℝ)*y)^2)) ?_).trans ?_
    · intro t ht
      obtain ⟨a,b,c',d⟩ := caps t ht
      have u : (1:ℝ) ≤ (E.modulus t:ℝ) * E.bound t := by
        exact_mod_cast Nat.mul_le_mul (v t ht).2.1 (hx.trans_le b)
      have l := Real.log_le_log (zero_lt_one.trans_le u)
        (show (E.modulus t:ℝ) * E.bound t ≤ (Q:ℝ)*y by exact_mod_cast Nat.mul_le_mul a c')
      exact mul_le_mul d (mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr c')) hC)
        (pow_le_pow_left₀ (Real.log_nonneg u) l 2) (sq_nonneg _) (by positivity))
        (by positivity) hb
    · simp [card,costCap]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → ℕ} {P T L U : ℕ}

theorem one_explicit (s : System A P) (l : (ι → ℕ) → ℝ) (ht : 0 < T)
    (hl : 0 < L) (hu : L ≤ U) {B : ℝ} (hb : 0 ≤ B)
    (cap : ∀ d ∈ support T P, |l d| ≤ B) (i : ι) :
    ∃ E, Budget (A i*L) (A i*U+1) (A i*(P*T^2))
      ((marked (T:=T) (P:=P) i i).card^2) (B^2) (fun f =>
      ∑ n ∈ Icc L U, presieve P n * weight A (marked T P i i) l n * f (form A i n)) E := by
  let S := marked T P i i
  have pos := s.pos
  have ai := s.slope i
  let f := fun (v : (ι → ℕ) × (ι → ℕ)) (h : ℕ → ℝ) =>
    Scheme11Single.row A v.1 v.2 P L U (fun n => h (form A i n))
  have hf : ∀ v ∈ S ×ˢ S, Slice (A i*(P*T^2)) (A i*L) (A i*U+1) (f v) := by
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
        (modulus_specs (v:=(d,e)) hd he ok).2.1),r,hr,hc,
        fun g => (eq L U g).trans (interval_row hr u g)⟩
    · exact .inl fun _ => no ok L U _
  obtain ⟨E,a,c,b⟩ := collect _ (by positivity : 0 < A i*(P*T^2)) (Nat.mul_pos ai hl)
    ((Nat.mul_le_mul_left (A i) hu).trans (Nat.le_succ _)) (sq_nonneg B) (fun v => l v.1*l v.2) f (by
    intro v hv
    obtain ⟨p,q⟩ := mem_product.mp hv
    have h : |l v.1*l v.2| ≤ B^2 := by
      rw [abs_mul,sq]
      exact mul_le_mul (cap _ (mem_filter.mp p).1) (cap _ (mem_filter.mp q).1) (abs_nonneg _) hb
    exact h) hf
  refine ⟨E,a,fun g => ?_,?_⟩
  case refine_2 =>
    simpa [S,sq,mul_assoc] using b
  dsimp only
  rw [Scheme11Single.transform_identity A l S P L U (fun n => g (form A i n)),← c]
  dsimp only
  rw [sum_product]

theorem pair_explicit (s : System A P) (l : (ι → ℕ) → ℝ) (ht : 0 < T)
    (hl : 0 < L) (hu : L ≤ U) {B : ℝ} (hb : 0 ≤ B)
    (cap : ∀ d ∈ support T P, |l d| ≤ B) {i j : ι} (ne : i ≠ j) (R : RosserCut) :
    ∃ E, Budget (A i*L) (A i*U+1) (A i*(P*(T^2*⌊R.D⌋₊)))
      ((marked (T:=T) (P:=P) i j).card^2 * ⌊R.D⌋₊) (B^2) (fun f =>
      ∑ n ∈ Icc L U, presieve P n * weight A (marked T P i j) l n *
        R.sift (form A j n) * f (form A i n)) E := by
  let S := marked T P i j
  let Q := Icc 1 ⌊R.D⌋₊
  have pos := s.pos
  have ai := s.slope i
  have rd : 0 < ⌊R.D⌋₊ := Nat.one_le_floor_iff _ |>.mpr R.level.le
  let f := fun v : (ι → ℕ) × ((ι → ℕ) × ℕ) => row A v.1 v.2.1 i j P v.2.2 L U
  have hf : ∀ v ∈ S ×ˢ (S ×ˢ Q), Slice (A i*(P*(T^2*⌊R.D⌋₊))) (A i*L) (A i*U+1) (f v) := by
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
      exact .inr ⟨_,modulus_budget hd he ok R t' (A i),r,hr,hc,
        fun g => (eq L U g).trans (interval_row hr u g)⟩
    · exact .inl (no ok L U)
  obtain ⟨E,a,c,b⟩ := collect _ (by positivity : 0 < A i*(P*(T^2*⌊R.D⌋₊)))
    (Nat.mul_pos ai hl)
    ((Nat.mul_le_mul_left (A i) hu).trans (Nat.le_succ _)) (sq_nonneg B) (fun v => l v.1*l v.2.1*coeff R v.2.2) f (by
    intro v hv
    obtain ⟨p,q⟩ := mem_product.mp hv
    obtain ⟨q,_⟩ := mem_product.mp q
    have h : |l v.1*l v.2.1| ≤ B^2 := by
      rw [abs_mul,sq]
      exact mul_le_mul (cap _ (mem_filter.mp p).1) (cap _ (mem_filter.mp q).1) (abs_nonneg _) hb
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_rosserCoefficient_le_one _ _ _ _ _)).trans h) hf
  refine ⟨E,a,fun g => ?_,?_⟩
  case refine_2 =>
    simpa [S,Q,sq,mul_assoc] using b
  dsimp only
  rw [transform_identity,← c]
  dsimp only
  rw [sum_product]
  simp only [sum_product,transform,f,S,Q]

end
end Erdos287.Scheme11ExplicitRows

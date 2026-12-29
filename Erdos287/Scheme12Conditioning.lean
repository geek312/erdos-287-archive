import Erdos287.Scheme12Mixture

/-! Exact change of law for the contracted Rosser square.
The test may depend jointly on all the unmarked hits. -/
namespace Erdos287.Scheme12Conditioning
open Finset Erdos287GapTheory Erdos287GapTheory.AffineSieve LocalModel PrimeConditioned
open Scheme11Pair (Marks)
open Scheme12Mixture
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T P : ℕ}
variable {roots : Roots ι T P}

def free (M : Marks roots) (p : PrimeIndex T P) :=
  oneSet M p \ univ.image (roots p)

def rate (M : Marks roots) (p : PrimeIndex T P) : ℝ :=
  (free M p).card / ((p.val:ℝ)-1)

def g (M : Marks roots) (p : PrimeIndex T P) (x : Residues p) : ℝ :=
  if x ∈ free M p then 1/((p.val:ℝ)-1) else 0

def α (M : Marks roots) (p : PrimeIndex T P) : ℝ :=
  mixRate ((p.val:ℝ)-1) (rate M p)

def V (M : Marks roots) : ℝ := ∏ p, (1-rate M p / ((p.val:ℝ)-1))

def label (M : Marks roots) (p : PrimeIndex T P) (x : Residues p) :=
  if x ∈ free M p then M.b p else x

def labels (M : Marks roots) (x : Sample T P) : Sample T P := fun p => label M p (x p)

omit [DecidableEq ι] in
theorem b_mem (M : Marks roots) (p : PrimeIndex T P) : M.b p ∈ free M p := by
  refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨(M.sep p).symm,mem_univ _⟩,?_⟩
  intro h
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  exact (M.outside p i).2 hi

omit [Fintype ι] [DecidableEq ι] in
private theorem card_one (M : Marks roots) (p : PrimeIndex T P) :
    ((oneSet M p).card:ℝ) = (p.val:ℝ)-1 := by
  simp [oneSet,ZMod.card,Nat.cast_sub (mem_filter.mp p.property).2.1.one_le]

omit [DecidableEq ι] in
theorem rate_formula (M : Marks roots) (inj : ∀ p, Function.Injective (roots p))
    (p : PrimeIndex T P) :
    rate M p = ((p.val:ℝ)-1-Fintype.card ι)/((p.val:ℝ)-1) := by
  have hs : univ.image (roots p) ⊆ oneSet M p := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨(M.outside p i).1,mem_univ _⟩
  rw [rate,free,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),
    card_image_of_injective _ (inj p),card_univ,card_one]

omit [DecidableEq ι] in
theorem rate_bounds (M : Marks roots) (p : PrimeIndex T P) (hp : 4 ≤ p.val) :
    0 ≤ rate M p ∧ rate M p ≤ 1 ∧ 0 ≤ α M p ∧ α M p ≤ 1 := by
  have hq : (4:ℝ) ≤ p.val := by exact_mod_cast hp
  have tp : 0 < (p.val:ℝ)-1 := by linarith
  have hr : 0 ≤ rate M p := by unfold rate; positivity
  have hu : rate M p ≤ 1 := by
    rw [rate,div_le_one tp,← card_one M p]
    exact_mod_cast card_le_card (show free M p ⊆ oneSet M p from sdiff_subset)
  have h := contracted_law (by linarith : 3 ≤ (p.val:ℝ)-1) hr hu
  exact ⟨hr,hu,h.1,h.2.1⟩

omit [DecidableEq ι] in
theorem local_law (M : Marks roots) (p : PrimeIndex T P) (hp : 4 ≤ p.val)
    (f : Residues p → ℝ) (hf : ∀ x ∈ free M p, f x = f (M.b p)) :
    (∑ x∈oneSet M p,(1-g M p x)*f x)/((oneSet M p).card:ℝ) =
      (1-rate M p/((p.val:ℝ)-1)) * ∑ x∈oneSet M p,prob M (α M p) p x * f x := by
  let t := (p.val:ℝ)-1
  let r := rate M p
  have hq : (4:ℝ) ≤ p.val := by exact_mod_cast hp
  have tp : 0<t := by dsimp [t]; linarith
  obtain ⟨hr,hu,_⟩ := rate_bounds M p hp
  have tr : 0 < t-r := by dsimp [r,t]; linarith
  have bm := (mem_sdiff.mp (b_mem M p)).1
  have del : (∑ x∈oneSet M p,g M p x*f x) = r * f (M.b p) := by
    have sub : free M p ⊆ oneSet M p := sdiff_subset
    have eq : ((oneSet M p).filter fun x => x ∈ free M p) = free M p :=
      filter_mem_eq_inter |>.trans (inter_eq_right.mpr sub)
    simp only [g,ite_mul,zero_mul,← sum_filter,eq,← mul_sum]
    rw [sum_congr rfl hf,sum_const,nsmul_eq_mul]
    dsimp [r,rate]; ring
  have move (x : Residues p) :
      (1-r/t)*(prob M (α M p) p x*f x) =
        (f x - if x=M.b p then r*f (M.b p) else 0)/t := by
    rw [α,contracted_prob M p hp hr hu]
    change (1-r/t)*(((if x=M.b p then 1-r else 1)/(t-r))*f x) = _
    by_cases hx : x=M.b p
    · subst x; rw [if_pos rfl,if_pos rfl]; field_simp
    · rw [if_neg hx,if_neg hx]; field_simp; ring
  change _ = (1-r/t)*_
  rw [mul_sum]
  simp only [move,← Finset.sum_div,sub_mul,one_mul,sum_sub_distrib,sum_ite_eq',bm,if_true,del,card_one]
  rfl

omit [DecidableEq ι] in
private theorem fiber_sum (M : Marks roots) (w : (p : PrimeIndex T P) → Residues p → ℝ)
    (f : Sample T P → ℝ) (hf : ∀ x, f (labels M x) = f x) :
    (∑ x∈Fintype.piFinset (oneSet M),(∏ p,w p (x p))*f x) =
      ∑ y∈Fintype.piFinset (oneSet M), f y * ∏ p,
        ∑ z∈oneSet M p,w p z*(if label M p z = y p then 1 else 0) := by
  let S := Fintype.piFinset (oneSet M)
  have valid (x) (hx : x∈S) : labels M x ∈ S := by
    apply Fintype.mem_piFinset.mpr
    intro p
    unfold labels label
    split
    · exact (mem_sdiff.mp (b_mem M p)).1
    · exact Fintype.mem_piFinset.mp hx p
  simp only [Finset.prod_univ_sum,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_eq_single (labels M x)]
  · simp only [labels,if_true,mul_one]
    change _ = f (labels M x)*_
    rw [hf,mul_comm]
  · intro y _ hy
    obtain ⟨p,hp⟩ := Function.ne_iff.mp hy.symm
    change label M p (x p) ≠ y p at hp
    rw [prod_eq_zero (mem_univ p) (by rw [if_neg hp,mul_zero]),mul_zero]
  · exact fun h => False.elim (h (valid x hx))

omit [DecidableEq ι] in
theorem change_of_law (M : Marks roots) (hp : ∀ p : PrimeIndex T P, 4 ≤ p.val)
    (f : Sample T P → ℝ) (hf : ∀ x, f (labels M x) = f x) :
    modelMean (oneSet M) (fun x => (∏ p, (1-g M p (x p))) * f x) =
      V M * mixMean M (α M) f := by
  rw [modelMean,mixMean,fiber_sum M (fun p x => 1-g M p x) f hf,
    fiber_sum M (fun p x => prob M (α M p) p x) f hf,Finset.sum_div,V,Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  rw [mul_div_assoc,← prod_div_distrib]
  conv_rhs => rw [mul_left_comm,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro p _
  apply local_law M p (hp p) (fun z => if label M p z = y p then 1 else 0)
  intro z hz
  simp only [label,hz,b_mem,if_true]

theorem square_invariant (M : Marks roots) (y : (ι→ℕ)→ℝ) (x : Sample T P) :
    Z roots y (labels M x)^2 = Z roots y x ^ 2 := by
  have mark (p : PrimeIndex T P) (i : ι) : labels M x p = roots p i ↔ x p = roots p i := by
    dsimp only [labels,label]
    split
    · rename_i h
      have miss : x p ≠ roots p i := fun e =>
        (mem_sdiff.mp h).2 (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
      exact iff_of_false (M.outside p i).2.symm miss
    · rfl
  have eq (u : ι→ℕ) (hu : u ∈ support T P) :
      centeredTuple roots (labels M x) u = centeredTuple roots x u := by
    rw [factored_localValue roots (supported_factors hu),factored_localValue roots (supported_factors hu)]
    simp only [localValue,mark]
  have aux (z : Sample T P) :
      Z roots y z = ∑ u∈support T P, y u*centeredTuple roots z u := by
    unfold Z; apply sum_congr rfl; intro r _; unfold centeredTuple; ring
  rw [aux,aux]
  exact congrArg (fun t : ℝ => t^2) (sum_congr rfl fun u hu => by rw [eq u hu])

theorem square_change_of_law (M : Marks roots) (hp : ∀ p : PrimeIndex T P, 4 ≤ p.val)
    (y : (ι→ℕ)→ℝ) :
    modelMean (oneSet M) (fun x => (∏ p, (1-g M p (x p))) * Z roots y x ^ 2) =
      V M * mixMean M (α M) (fun x => Z roots y x ^ 2) :=
  change_of_law M hp _ (square_invariant M y)


omit [DecidableEq ι] in
theorem V_pos (M : Marks roots) (hp : ∀ p : PrimeIndex T P, 4 ≤ p.val) : 0 < V M := by
  refine prod_pos fun p _ => sub_pos.mpr ?_
  have h : (4:ℝ) ≤ p.val := by exact_mod_cast hp p
  exact (div_lt_one (by linarith : (0:ℝ) < p.val-1)).mpr
    ((rate_bounds M p (hp p)).2.1.trans_lt (by linarith))

theorem conditioned_tail {W d : ℕ} (hW : W ≠ 0) (hd : 2 ≤ d)
    {r : Roots ι T (preMod W (d+1))} (M : Marks r) (inj : ∀ p,Function.Injective (r p))
    {y : (ι→ℕ)→ℝ} {B : ℝ} (hB : 0 ≤ B) (hy : ∀ u∈support T (preMod W (d+1)),|y u|≤B)
    (cap : 3*((Fintype.card ι:ℝ)+1)^2 ≤ d) :
    let P := preMod W (d+1)
    let c := 3*((Fintype.card ι:ℝ)+1)^2
    |modelMean (oneSet M) (fun x => (∏ p, (1-g M p (x p))) * Z r y x ^ 2) -
        V M * Ordinary.diagonal y T P| ≤
      V M * (B^2*(sieveMass P T)^(Fintype.card ι)*(2*c/d)) := by
  intro P c
  have hp (p : PrimeIndex T P) : 4≤p.val := by
    obtain ⟨_,pr,co⟩ := mem_filter.mp p.property
    by_contra! hn
    exact (pr.dvd_iff_not_coprime.mp (prime_dvd_preMod pr hW (Or.inr (by omega)))) co.symm
  have hv := V_pos M hp
  rw [square_change_of_law M hp y,← mul_sub,abs_mul,abs_of_pos hv]
  exact mul_le_mul_of_nonneg_left (mixture_tail hW hd M inj (α M)
    (fun p => (rate_bounds M p (hp p)).2.2) hB hy cap) hv.le

end
end Erdos287.Scheme12Conditioning

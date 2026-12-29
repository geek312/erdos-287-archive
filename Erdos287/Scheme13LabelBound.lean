import Erdos287.Scheme12Projection

/-! Relative Gram error on an injectively encoded finite support.
Deleting one label can only increase the coefficient. -/
namespace Erdos287.Scheme13LabelBound
open Finset Erdos287GapTheory.AffineSieve LocalModel PrimeConditioned Ordinary
open scoped Classical
noncomputable section
variable {α ι : Type*} {P T : ℕ}

abbrev Config (ι : Type*) (T P : ℕ) := PrimeIndex T P → PairLabel ι

def lift (s : Finset α) (e : α → Labels ι T P) (y : α → ℝ) (l : Labels ι T P) :=
  if h : ∃ a ∈ s, e a = l then y h.choose else 0

def pair (e : α → Labels ι T P) (a b : α) : Config ι T P := fun p => (e a p,e b p)

def mass (s : Finset α) (e : α → Labels ι T P) (y : α → ℝ) (x : Config ι T P) :=
  lift s e y (fun p => (x p).1) * lift s e y (fun p => (x p).2)

def Stable (s : Finset α) (e : α → Labels ι T P) (y : α → ℝ) :=
  ∀ a ∈ s, ∀ p, ∃ b ∈ s, e b = Function.update (e a) p none ∧ y a ≤ y b

variable {s : Finset α} {e : α → Labels ι T P} {y : α → ℝ}

theorem encoded (he : Set.InjOn e s) {a : α} (ha : a ∈ s) : lift s e y (e a) = y a := by
  have h : ∃ b ∈ s, e b = e a := ⟨a,ha,rfl⟩
  rw [lift,dif_pos h,he h.choose_spec.1 ha h.choose_spec.2]

theorem nonneg (hy : ∀ a ∈ s, 0 ≤ y a) (l : Labels ι T P) : 0 ≤ lift s e y l := by
  unfold lift
  split
  next h => exact hy _ h.choose_spec.1
  next => exact le_rfl

theorem improve (he : Set.InjOn e s) (hy : ∀ a ∈ s, 0 ≤ y a) (del : Stable s e y)
    (l : Labels ι T P) (p) : lift s e y l ≤ lift s e y (Function.update l p none) := by
  by_cases h : ∃ a ∈ s, e a = l
  · obtain ⟨a,ha,rfl⟩ := h
    obtain ⟨b,hb,E,hb'⟩ := del a ha p
    rw [← E,encoded he ha,encoded he hb]
    exact hb'
  · rw [show lift s e y l = 0 by rw [lift,dif_neg h]]
    exact nonneg hy _

theorem better (he : Set.InjOn e s) (hy : ∀ a ∈ s, 0 ≤ y a) (del : Stable s e y)
    (x : Config ι T P) (p) :
    mass s e y x ≤ mass s e y (Function.update x p (none,none)) := by
  have step (f : PairLabel ι → Option ι) (hf : f (none,none) = none) :
      lift s e y (fun q => f (x q)) ≤
      lift s e y (fun q => f (Function.update x p (none,none) q)) := by
    refine (improve he hy del _ p).trans_eq ?_
    congr 1
    funext q
    by_cases h : q=p <;> simp [h,hf]
  exact mul_le_mul (step Prod.fst rfl) (step Prod.snd rfl) (nonneg hy _) (nonneg hy _)

theorem expand [Fintype ι] [DecidableEq ι] (he : Set.InjOn e s) (y : α → ℝ) (b : Config ι T P → ℝ) :
    (∑ x, mass s e y x * b x) =
      ∑ a ∈ s, ∑ a' ∈ s, y a * y a' * b (pair e a a') := by
  let j := fun u : α × α => pair e u.1 u.2
  have inj : Set.InjOn j (s ×ˢ s : Finset _) := by
    intro u hu v hv eq
    obtain ⟨a,b⟩ := mem_product.mp hu
    obtain ⟨c,d⟩ := mem_product.mp hv
    exact Prod.ext (he a c (funext fun p => congrArg Prod.fst (congrFun eq p)))
      (he b d (funext fun p => congrArg Prod.snd (congrFun eq p)))
  have eq : (∑ x ∈ (s ×ˢ s).image j, mass s e y x * b x) =
      ∑ x, mass s e y x * b x := by
    refine sum_subset (subset_univ _) fun x _ h => ?_
    by_cases h1 : ∃ a ∈ s, e a = fun p => (x p).1
    · have h2 : ¬ ∃ a ∈ s, e a = fun p => (x p).2 := by
        rintro ⟨d,hd,ed⟩
        obtain ⟨a,ha,ea⟩ := h1
        apply h
        refine mem_image.mpr ⟨(a,d),mem_product.mpr ⟨ha,hd⟩,?_⟩
        funext p
        exact Prod.ext (congrFun ea p) (congrFun ed p)
      simp only [mass,lift,dif_neg h2,mul_zero,zero_mul]
    · simp only [mass,lift,dif_neg h1,zero_mul]
  rw [← eq,sum_image inj,sum_product]
  refine sum_congr rfl fun a ha => sum_congr rfl fun a' ha' => ?_
  change lift s e y (e a) * lift s e y (e a') * _ = _
  rw [encoded he ha,encoded he ha']

theorem large {W d : ℕ} (hW : W ≠ 0) (hd : 0 < d)
    (p : PrimeIndex T (preMod W (d+1))) : 2 ≤ (p.val:ℝ)-1 := by
  have hp : 3 ≤ p.val := by
    obtain ⟨_,pr,co⟩ := mem_filter.mp p.property
    by_contra! hn
    exact (pr.dvd_iff_not_coprime.mp (prime_dvd_preMod pr hW (Or.inr (by omega)))) co.symm
  have h : (3:ℝ) ≤ p.val := by exact_mod_cast hp
  linarith

variable [Fintype ι] [DecidableEq ι]

theorem relative {W d : ℕ} (hW : W ≠ 0) (hd : 0 < d)
    {enc : α → Labels ι T (preMod W (d+1))} (he : Set.InjOn enc s)
    (hy : ∀ a ∈ s, 0 ≤ y a) (del : Stable s enc y)
    {c : ℝ} (hc : 0 ≤ c) (cap : c ≤ d)
    (D : PrimeIndex T (preMod W (d+1)) → PairLabel ι → ℝ)
    (hD : ∀ p, (∑ z, |D p z|) ≤ c/((p.val:ℝ)-1)^2) :
    let m := ∑ u ∈ s, ∑ v ∈ s, y u*y v*∏ p,pairedBase p (enc u p,enc v p)
    |(∑ u ∈ s, ∑ v ∈ s, y u*y v*∏ p,
        (pairedBase p (enc u p,enc v p)+D p (enc u p,enc v p))) - m| ≤
      2*c/d * m := by
  intro m
  let Q := PrimeIndex T (preMod W (d+1))
  have hb (p : Q) (z : PairLabel ι) : 0 ≤ pairedBase p z := by
    have h : 0 < (p.val:ℝ)-1 := by linarith only [large hW hd p]
    dsimp only [pairedBase,ordinaryLabel]
    split_ifs <;> positivity
  let w := mass s enc y
  have hw (x) : |w x| ≤ w x := (abs_of_nonneg
    (mul_nonneg (nonneg hy _) (nonneg hy _))).le
  have h := Scheme12AuxModel.tensor_error (none,none) w w hw (better he hy del)
    (fun p z => pairedBase p z) (fun p z => pairedBase p z + D p z)
    hb (by intro p; simp [pairedBase,ordinaryLabel]) (fun p => c/((p.val:ℝ)-1)^2)
    (fun p => by simpa only [add_sub_cancel_left] using hD p)
  have z := h.trans (mul_le_mul_of_nonneg_right
    (Scheme11Euler.sieve_euler_tail (T:=T) hW hd hc cap)
    (sum_nonneg fun x _ => mul_nonneg ((abs_nonneg _).trans (hw x))
      (prod_nonneg fun p _ => hb p _)))
  unfold w at z
  rw [expand he,expand he] at z
  exact z

end
end Erdos287.Scheme13LabelBound

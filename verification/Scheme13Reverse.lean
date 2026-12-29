import Erdos287.Scheme13FarWindow

/-!
Two-sided diagonal comparisons for the far window.
The main isolation argument needs only a lower single and an upper pair
estimate. Here we also bound the opposite errors, retaining the cost
of sharing a prime with the auxiliary divisor.
-/
namespace Erdos287.Scheme13Reverse
open Finset Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open Transfer LocalModel Ordinary PrimeConditioned
open Scheme11Projection Scheme11Grouped Scheme12AuxModel Scheme12Centered Scheme12AuxRows
open Scheme12AuxTail Scheme12Deletion Scheme12Projection Scheme12Relative
open Scheme12FarCDF Scheme13FarPresieve Scheme13Dimensions
open Scheme13BoxLaw Scheme13Tilt Scheme13Normalizers Scheme13Collisions Scheme13Truncation
open Scheme13Retention Scheme13Frame Scheme13Gram Scheme13Diagonal Scheme13RelativeBoxes
open Scheme13System Scheme13Double
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {k P T J X d : ℕ} {N h W R : ℝ}

/-- A single fiber is bounded by its untruncated tensor product. -/
theorem fold_one (m : ι) (v : ℕ → ℝ) (hv : ∀ r, 0 ≤ v r)
    (hn : 1 < N) (P : ℕ) (u : ι → ℕ) :
    0 ≤ folded m (tensor v) (bound N) P u ∧
    folded m (tensor v) (bound N) P u ≤ total P N v * tensor v (rest m u) := by
  let S := fiber m u (bound N) P
  have other (r) (hr : r ∈ S) (i : ι) (hi : i ≠ m) : r i = u i := by
    rw [← (mem_filter.mp hr).2]
    simp only [eraseSlot, Function.update_of_ne hi]
  have inj : Set.InjOn (fun r : ι → ℕ => r m) ↑S := by
    intro a ha b hb e
    funext i
    by_cases hi : i = m
    · subst i; exact e
    exact (other _ ha _ hi).trans (other _ hb _ hi).symm
  have sub : S.image (fun r => r m) ⊆ sieveAtoms P N :=
    image_subset_iff.mpr fun r hr =>
      Fintype.mem_piFinset.mp ((supp_mem hn).mp (mem_filter.mp hr).1).1 m
  constructor
  · exact sum_nonneg fun _ _ => div_nonneg (prod_nonneg fun _ _ => hv _) (Nat.cast_nonneg _)
  have z := sum_le_sum_of_subset_of_nonneg sub (f:=fun a => v a / (a.totient:ℝ))
    (fun _ _ _ => div_nonneg (hv _) (Nat.cast_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right z
    (show 0 ≤ tensor v (rest m u) from prod_nonneg fun _ _ => hv _))
  rw [sum_image inj, sum_mul]
  refine le_of_eq (sum_congr rfl fun r hr => ?_)
  have e : (fun i : Remaining m => r i) = rest m u :=
    funext fun i => other _ hr _ i.property
  rw [tensor,Fintype.prod_eq_mul_prod_subtype_ne _ m]
  have eq : (∏ i : Remaining m, v (r i)) = tensor v (rest m u) :=
    congrArg (tensor v) e
  rw [eq]
  ring

theorem upper_one (m : ι) (v : ℕ → ℝ) (hv : ∀ r, 0 ≤ v r)
    (hn : 1 < N) (P : ℕ) :
    projectedDiagonal m (tensor v) (bound N) P ≤
      (total P N (fun r => v r ^ 2))^(Fintype.card ι-1) * (total P N v)^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (reference m v hn P) (sq_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun u _ => ?_
  have a := fold_one m v hv hn P u
  change (folded m (tensor v) (bound N) P u)^2 * invs m u ≤ _
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.1 a.2 2)
    (show 0 ≤ invs m u from prod_nonneg fun _ _ => by positivity)) ?_
  exact le_of_eq (by ring)

theorem mass_and_prime (hw : J ≠ 0)
    (f : Frame (Fintype.card ι) (preMod J (precut (Fintype.card ι)+1)) N h W)
    (r : Roots ι (bound N) (preMod J (precut (Fintype.card ι)+1)))
    (inj : ∀ p, Function.Injective (r p)) :
    let P := preMod J (precut (Fintype.card ι)+1)
    let y := tensor (ι:=ι) (value N h W)
    let B := second P N h W
    let A := first P N h W
    let m₀ := modelMean full (fun x => Z r y x ^ 2)
    ((1-ε) * B^Fintype.card ι ≤ m₀ ∧ m₀ ≤ (1+ε) * B^Fintype.card ι) ∧
    ∀ m, (1-ε) * (B^(Fintype.card ι-1) * A^2) ≤
      modelMean (sifted r m) (fun x => Z r y x ^ 2) ∧
      modelMean (sifted r m) (fun x => Z r y x ^ 2) ≤ (1+ε) * (B^(Fintype.card ι-1) * A^2) := by
  intro P y B A m₀
  have k := f.shape.kp
  obtain ⟨hd,cap,cap',_⟩ := range_cut k
  have bp : 0 < B := f.second_pos
  have ap : 0 < A := f.first_pos
  have hmodel := models hw f r inj
  refine ⟨hmodel.1, fun m => ⟨hmodel.2 m, ?_⟩⟩
  have e : (Fintype.card (Remaining m):ℝ) = (Fintype.card ι:ℝ) - 1 := by
    rw [remaining_count,Nat.cast_sub k,Nat.cast_one]
  have cm : 2*((Fintype.card (Remaining m):ℝ)+1)*Fintype.card (Remaining m)
      ≤ 2*(Fintype.card ι:ℝ)^2 := by
    rw [e]; linarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]
  have cc := cm.trans (le_trans (by linarith only [sq_nonneg (Fintype.card ι:ℝ)]) cap')
  have l := single_bound f m
  change (1-4/1000000)*(B^(Fintype.card ι-1)*A^2) ≤ _ at l
  have p : 0 < B^(Fintype.card ι-1)*A^2 := by positivity
  have a := rel_bound k rfl cm (single_relative hw hd r inj f.decreases m cc)
    ((mul_nonneg (by norm_num) p.le).trans l)
  have b : projectedDiagonal m y (bound N) P ≤ B^(Fintype.card ι-1)*A^2 :=
    upper_one m _ f.val_nn f.hn P
  unfold ε
  exact a.2.trans (by unfold y P at b; linarith only [b,p])

/-- The increment of the tilted first moment costs at most three times
the coordinate unit.  In particular one can budget 1/200 per mark. -/
theorem tilt_point {y : ℝ} (hy : 0 ≤ y) (hw : 1 < W) (h : y ≤ W-1) :
    exp (y/W) * Scheme10.KernelBox.g y ≤ Scheme10.KernelBox.g y + 3/W := by
  have w := zero_lt_one.trans hw
  have q : exp (y/W) ≤ 3 :=
    (exp_le_exp.mpr ((div_le_one w).mpr (by linarith))).trans (by linarith [exp_one_lt_d9])
  have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(y/W))) (exp_pos (y/W)).le
  rw [← Real.exp_add,add_neg_cancel,exp_zero] at a
  have b := mul_le_mul_of_nonneg_right q (div_nonneg hy w.le)
  have c : exp (y/W) ≤ 1 + 3*(y/W) := by linarith only [a,b]
  field_simp at c
  unfold Scheme10.KernelBox.g
  have p : 0 < 1+y := by linarith
  field_simp
  linarith only [c]

theorem tilt_first (f : Frame k P N h W) :
    total P N (fun r => tilted N h W r * value N h W r) ≤
      first P N h W * exp (1/200) := by
  let L := residueDensity P * log N * h
  have pos : 0 < L := f.lower
  have w := zero_lt_one.trans f.shape.wpos
  have s := step_bracket f.nn f.pos f.pre f.onset f.shape.small ({0} : Finset ℕ)
    (fun _ => 1) (fun _ => W-1) (fun _ _ => zero_le_one)
    (fun _ _ => sub_nonneg.mpr f.shape.wpos.le) (by simp)
  simp only [sum_singleton, one_mul, cdf] at s
  have z : sieveMass P (N^(h*(W-1))) ≤ W*L := by
    apply (div_le_iff₀ pos).mp
    change _ / (_ * _ * _) ≤ _
    rw [← div_div]
    linarith only [(abs_le.mp s).2,dy_tiny]
  have a : 60194/100 * L ≤ first P N h W :=
    (le_div_iff₀ pos).mp (scalar f.shape f.moments).1
  calc
    _ ≤ first P N h W + 3/W*sieveMass P (N^(h*(W-1))) := by
      change _ ≤ total _ _ _ + 3/W * ∑ i ∈ sieveAtoms P (N^(h*(W-1))), (i.totient:ℝ)⁻¹
      rw [← atoms_le f.hn f.shape.hpos f.shape.cap, sum_filter, mul_sum]
      unfold total
      rw [← sum_add_distrib]
      refine sum_le_sum fun r _ => ?_
      unfold value cut tilted
      split
      next hr =>
        simpa only [if_pos hr,div_eq_mul_inv,add_mul] using mul_le_mul_of_nonneg_right
          (tilt_point (arg_nonneg f.hn f.shape.hpos r) f.shape.wpos hr)
          (show (0:ℝ) ≤ (r.totient:ℝ)⁻¹ by positivity)
      next hr => simp [hr]
    _ ≤ first P N h W + 3/W*(W*L) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left z (by positivity))
    _ ≤ first P N h W * (1/200+1) := by
      rw [← mul_assoc (3/W),div_mul_cancel₀ _ w.ne']
      linarith only [a,pos]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) f.first_pos.le

/-- Retain the same product-tail and collision budget with any set of
at most 200 first-power coordinates. -/
theorem marked_lower (f : Frame (Fintype.card ι) P N h W)
    (S : Finset ι) (hs : S.card ≤ 200) :
    let v := fun i : ι => if i ∈ S then value N h W else fun r => value N h W r ^ 2
    (1-2/1000000) * (∏ i, total P N (v i)) ≤ joint P N v := by
  intro v
  have hv (i : ι) : Law P N (v i) := by
    unfold v
    split
    · exact f.one_law
    · exact f.two_law
  let u := fun i : ι => rate W + if i ∈ S then (1:ℝ)/200 else 0
  have hu : (∑ i, u i) ≤ (Fintype.card ι:ℝ)*rate W + 1 := by
    unfold u
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter]
    have e : (univ.filter (fun i => i ∈ S)) = S := by ext; simp
    rw [e,sum_const,nsmul_eq_mul]
    have c : (S.card:ℝ) ≤ 200 := by exact_mod_cast hs
    linarith only [c]
  refine joint_lower hv f.hn f.shape f.small u hu ?_
  intro i
  by_cases hi : i ∈ S
  · have p : 0 ≤ rate W := add_nonneg (drift_range f.shape).1
      (mul_nonneg (by norm_num) (one_div_pos.mpr (dy_pos _)).le)
    have a := (tilt_first f).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (le_add_of_nonneg_left p)) f.first_pos.le)
    simpa only [v,u,if_pos hi,first] using a
  · simpa only [v,u,if_neg hi,add_zero,second] using f.mgf

def two (v : ℕ → ℝ) : Sites ι → ℕ → ℝ
  | none => v
  | some none => v
  | some (some _) => fun r => v r ^ 2

theorem keep_two (f : Frame (k+2) P N h W) :
    (1-2/1000000) * ((first P N h W)^2 * (second P N h W)^k) ≤
      joint P N (two (ι:=Fin k) (value N h W)) := by
  let S : Finset (Sites (Fin k)) := {none, some none}
  have hc : Fintype.card (Sites (Fin k)) = k+2 := by simp [Sites]
  have F : Frame (Fintype.card (Sites (Fin k))) P N h W := by rwa [hc]
  have b := marked_lower F S (by simp [S])
  have e : (fun i : Sites (Fin k) => if i ∈ S then value N h W else fun r => value N h W r^2)
      = two (ι:=Fin k) (value N h W) := by
    funext i
    rcases i with _ | _ | i <;> simp [S,two]
  dsimp only at b
  rw [e,Fintype.prod_option,Fintype.prod_option] at b
  simpa [S, two, first, second, sq, mul_assoc] using b

open private truncated from Erdos287.Scheme11DoubleProjection

/-- Summing a folded coordinate against any test on those that remain. -/
theorem sum_drop (y : (Option ι → ℕ) → ℝ) (g : (ι → ℕ) → ℝ) (T P : ℕ) :
    (∑ u ∈ support T P, dropY T P y u * g u * ∏ i, ((u i).totient:ℝ)⁻¹) =
      ∑ v ∈ support T P, y v * g (v ∘ some) * ∏ i, ((v i).totient:ℝ)⁻¹ := by
  have eg (u : ι → ℕ) :
      fiber none (fun o => o.elim 1 u) T P =
        (support T P).filter (fun v => v ∘ some = u) := by
    ext v
    simp only [fiber,mem_filter,and_congr_right_iff]
    intro _
    constructor
    · intro h; funext i
      simpa [eraseSlot] using congrFun h (some i)
    · intro h; subst u
      funext o; cases o <;> simp [eraseSlot]
  rw [← sum_fiberwise_of_maps_to (g:=fun v : Option ι → ℕ => v ∘ some)
    (s:=support T P) (t:=support T P) (fun _ h => truncated h)]
  apply sum_congr rfl
  intro u _
  unfold dropY folded
  rw [eg,sum_mul,sum_mul]
  refine sum_congr rfl fun v hv => ?_
  rw [← (mem_filter.mp hv).2, Fintype.prod_option]
  simp only [Function.comp_apply,div_eq_mul_inv]
  ring

theorem cross_two (v : ℕ → ℝ) (hn : 1 < N) (P : ℕ) :
    let z := eraseTwo (ι:=ι) ⌊N⌋₊ P (pad (bound N) P (tensor v))
    (∑ u ∈ support ⌊N⌋₊ P, z u * tensor v u * ∏ i, ((u i).totient:ℝ)⁻¹) =
      joint P N (two (ι:=ι) v) := by
  intro z
  have h := cut_le hn
  have sub : support (ι:=Sites ι) (bound N) P ⊆ support ⌊N⌋₊ P := by
    intro u hu
    obtain ⟨b,q,a,c⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_),q.trans h,a,c⟩
    obtain ⟨lo,hi⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp b i)
    exact mem_Icc.mpr ⟨lo,hi.trans h⟩
  unfold z eraseTwo Scheme13Retention.joint
  rw [sum_drop,sum_drop]
  symm
  refine sum_subset_zero_on_sdiff sub ?_ ?_
  · intro v hv
    simp [pad,(mem_sdiff.mp hv).2]
  intro r hr
  simp only [pad,if_pos hr,tensor]
  rw [Fintype.prod_option,Fintype.prod_option]
  conv_rhs =>
    enter [1,1]
    rw [Fintype.prod_option,Fintype.prod_option]
  conv_rhs =>
    enter [2]
    rw [Fintype.prod_option,Fintype.prod_option]
  simp only [two,Function.comp_apply,div_eq_mul_inv,prod_mul_distrib,prod_pow]
  ring

open private extend foldAll drop_bound from Erdos287.Scheme12DoubleBox

theorem fold_two (v : ℕ → ℝ) (hv : ∀ r, 0 ≤ v r) (P T : ℕ) (N : ℝ) (u : Fin k → ℕ) :
    let z := eraseTwo ⌊N⌋₊ P (pad T P (tensor v))
    0 ≤ z u ∧ z u ≤ (total P N v)^2 * tensor v u := by
  intro z'
  let y : (Sites (Fin k) → ℕ) → ℝ := pad T P (tensor v)
  have hp (u) : 0 ≤ y u ∧ y u ≤ tensor v u := by
    have h : 0 ≤ tensor v u := prod_nonneg fun _ _ => hv _
    unfold y pad
    split <;> simp [h]
  have h (u) := drop_bound (P:=P) (R:=N) (y:=y) (z:=tensor v)
    (fun u => (hp u).1) (fun u => (hp u).2) u
  have b (u) := drop_bound (P:=P) (R:=N) (y:=dropY ⌊N⌋₊ P y) (z:=foldAll P N (tensor v))
    (fun r => (h r).1) (fun r => (h r).2) u
  have z (u : Fin k → ℕ) : foldAll P N (foldAll P N (tensor v)) u =
      (total P N v)^2*tensor v u := by
    rw [show foldAll P N (tensor (ι:=Sites (Fin k)) v) =
        fun r => total P N v * tensor v r from funext (fold_tensor v)]
    change (∑ a ∈ sieveAtoms P N, total P N v * tensor v (extend a u) / (a.totient:ℝ)) = _
    simp_rw [mul_div_assoc]
    rw [← mul_sum,sq,mul_assoc]
    exact congrArg (total P N v * ·) (fold_tensor v u)
  exact ⟨(b u).1,(b u).2.trans_eq (z u)⟩

theorem diag_ref (v : ℕ → ℝ) (P : ℕ) (N : ℝ) :
    diagonal (ι:=Fin k) (tensor v) ⌊N⌋₊ P ≤ (total P N (fun r => v r^2))^k := by
  let w := fun (r : Fin k → ℕ) => ∏ i, v (r i)^2/((r i).totient:ℝ)
  have eq : ∑ r ∈ atomBox (Fin k) P N, w r = (total P N (fun r => v r^2))^k := by
    unfold atomBox w
    rw [← prod_univ_sum (fun _ : Fin k => sieveAtoms P N)
      (fun _ r => v r^2 / (r.totient:ℝ)),prod_const,card_univ,Fintype.card_fin]
    rfl
  rw [← eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show support (ι:=Fin k) ⌊N⌋₊ P ⊆ atomBox (Fin k) P N from fun _ h => (support_box.mp h).1)
    (fun _ _ _ => prod_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
  refine le_of_eq (sum_congr rfl fun u _ => ?_)
  simp only [tensor,w,div_eq_mul_inv,prod_mul_distrib,prod_pow]

/-- A tangent inequality at the complete two-mark fold. The common
truncation of both marks appears only in its linear term. -/
theorem diagonal_lower (f : Frame (k+2) P N h W) :
    let v := value N h W
    let z := eraseTwo (ι:=Fin k) ⌊N⌋₊ P (pad (bound N) P (tensor v))
    (1-4/1000000) * (second P N h W ^ k * first P N h W ^ 4) ≤ diagonal z ⌊N⌋₊ P := by
  intro v z
  let A := first P N h W
  let B := second P N h W
  have e := keep_two f
  rw [← cross_two _ f.hn] at e
  have b : diagonal (ι:=Fin k) (tensor v) ⌊N⌋₊ P ≤ B^k := diag_ref v P N
  let w := fun u : Fin k → ℕ => ∏ i, ((u i).totient:ℝ)⁻¹
  change (1-2/1000000)*(A^2 * B^k) ≤
    ∑ u ∈ support ⌊N⌋₊ P, z u * tensor v u * w u at e
  change (1-4/1000000)*(B^k*A^4) ≤ _
  refine le_trans (b:=2*A^2 * (∑ u ∈ support ⌊N⌋₊ P, z u * tensor v u * w u) -
    A^4 * diagonal (ι:=Fin k) (tensor v) ⌊N⌋₊ P) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg A),
      mul_le_mul_of_nonneg_left b (show 0 ≤ A^4 by positivity)]
  unfold diagonal
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun u _ => ?_
  have nn : 0 ≤ w u := prod_nonneg fun _ _ => by positivity
  change 2*A^2 * (z u * tensor v u * w u) - A^4 * ((tensor v u)^2 * w u) ≤ (z u)^2 * w u
  linarith only [mul_nonneg (sq_nonneg (z u - A^2 * tensor v u)) nn]

/-- Unnormalize the collision estimate before restricting to the
product support. This keeps the auxiliary mass explicit. -/
theorem collision_raw {v : ι → ℕ → ℝ} (hv : ∀ i, Law P N (v i)) (hd : 0 < d)
    (small : ∀ p : ℕ, p.Prime → p ≤ d+1 → p ∣ P) :
    (∑ r ∈ atomBox ι P N,
      if ¬Pairwise (fun i j => (r i).Coprime (r j)) then
        ∏ i, v i (r i) / ((r i).totient:ℝ) else 0) ≤
      (Fintype.card ι:ℝ)^2/d * (∏ i, total P N (v i)) := by
  have z := shared hv hd small
  rw [← div_le_iff₀ (prod_pos fun i _ => (hv i).pos),sum_div]
  refine le_trans (le_of_eq (sum_congr rfl fun r _ => ?_)) z
  split
  · simp only [prob,prod_div_distrib]
  · exact zero_div _

def aux (R : ℝ) (a : ℕ) : ℝ := if a ≤ ⌊R⌋₊ then 1 else 0

theorem aux_mass (hu : R ≤ N) (P : ℕ) : total P N (aux R) = sieveMass P R := by
  have sub : (sieveAtoms P N).filter (fun a => a ≤ ⌊R⌋₊) = sieveAtoms P R := by
    ext a
    simp only [sieveAtoms,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨⟨p,_⟩,b⟩,h⟩
      exact ⟨⟨p,h⟩,b⟩
    · rintro ⟨⟨p,h⟩,b⟩
      exact ⟨⟨⟨p,h.trans (Nat.floor_mono hu)⟩,b⟩,h⟩
  change _ = ∑ a ∈ sieveAtoms P R, (a.totient:ℝ)⁻¹
  rw [← sub,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  unfold aux
  split <;> simp [one_div]

theorem aux_law (hr : 1 ≤ R) (hu : R ≤ N) (P : ℕ) : Law P N (aux R) := by
  refine ⟨fun a => ?_,fun {a r} _ har => ?_,?_⟩
  · unfold aux; split <;> norm_num
  · unfold aux
    split
    next h => rw [if_pos (har.trans h)]
    next => split <;> norm_num
  · rw [aux_mass hu]
    exact Scheme11SelbergAux.mass_pos P hr

/-- Bad labels are charged only when a prime occurs in both the
auxiliary divisor and some ordinary coordinate. -/
theorem overlap (f : Frame (k+2) P N h W) (hr : 1 ≤ R) (hu : R ≤ N) :
    (∑ u ∈ support (ι:=Fin k) ⌊N⌋₊ P, ∑ a ∈ sieveAtoms P R,
        if ¬(∀ i, a.Coprime (u i)) then
          tensor (value N h W) u ^ 2 * (∏ i, ((u i).totient:ℝ)⁻¹) * (a.totient:ℝ)⁻¹ else 0) ≤
      1/1000000 * (sieveMass P R * second P N h W ^ k) := by
  let D := precut (k+2)
  let v := fun i : Option (Fin k) => i.elim (aux R) (fun _ r => value N h W r ^ 2)
  have hv (i : Option (Fin k)) : Law P N (v i) := by
    cases i
    · exact aux_law hr hu P
    · exact f.two_law
  have hD : 0 < D := (range_cut f.shape.kp).1
  have z := collision_raw hv hD f.small
  have c : (Fintype.card (Option (Fin k)):ℝ)^2 / D ≤ 1/1000000 := by
    rw [div_le_iff₀ (by positivity)]
    simp only [D,precut,Fintype.card_option,Fintype.card_fin]
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have all : (∏ i, total P N (v i)) = sieveMass P R * second P N h W ^ k := by
    rw [Fintype.prod_option]
    simp only [v,Option.elim_none,Option.elim_some,prod_const,card_univ,Fintype.card_fin,
      aux_mass hu,second]
  rw [all] at z
  refine le_trans ?_ (z.trans (mul_le_mul_of_nonneg_right c
    (mul_nonneg (Scheme11SelbergAux.mass_pos P hr).le (pow_nonneg f.second_pos.le _))))
  let S := support (ι:=Fin k) ⌊N⌋₊ P ×ˢ sieveAtoms P R
  let E := fun t : (Fin k → ℕ) × ℕ => extend t.2 t.1
  have inj : Set.InjOn E ↑S := by
    intro x _ y _ h
    exact Prod.ext (funext fun i => congrFun h (some i)) (congrFun h none)
  have sub : S.image E ⊆ atomBox (Option (Fin k)) P N := by
    intro r hr
    obtain ⟨⟨u,a⟩,h,rfl⟩ := mem_image.mp hr
    obtain ⟨hs,ha⟩ := mem_product.mp h
    refine Fintype.mem_piFinset.mpr fun i => ?_
    cases i with
    | none =>
      obtain ⟨b,t⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp b).1,
        (mem_Icc.mp b).2.trans (Nat.floor_mono hu)⟩,t⟩
    | some i => exact Fintype.mem_piFinset.mp (support_box.mp hs).1 i
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun r _ _ => ?_))
  · rw [sum_image inj]
    unfold S
    rw [sum_product]
    refine sum_le_sum fun u _ => sum_le_sum fun a ha => ?_
    change _ ≤ if ¬Pairwise (fun i j => (extend a u i).Coprime (extend a u j)) then
      ∏ i, v i (extend a u i) / ((extend a u i).totient:ℝ) else 0
    split
    next bad =>
      have bad' : ¬Pairwise (fun i j => (extend a u i).Coprime (extend a u j)) :=
        fun h => bad (fun i => h (show none ≠ some i by simp))
      rw [if_pos bad',Fintype.prod_option]
      have m : aux R a = 1 := if_pos (mem_Icc.mp (mem_filter.mp ha).1).2
      simp only [v,extend,Option.elim_none,Option.elim_some,m,tensor,div_eq_mul_inv,
        prod_mul_distrib,prod_pow]
      exact le_of_eq (by ring)
    next =>
      split
      · exact prod_nonneg fun i _ => div_nonneg ((hv i).nn _) (Nat.cast_nonneg _)
      · exact le_rfl
  · split
    · exact prod_nonneg fun i _ => div_nonneg ((hv i).nn _) (Nat.cast_nonneg _)
    · exact le_rfl

open private atom_support from Erdos287.Scheme12AuxTail

theorem separated {u : ι → ℕ} {a : ℕ} (hR : ⌊R⌋₊ ≤ X)
    (hu : u ∈ support X P) (ha : a ∈ sieveAtoms P R)
    (good : ∀ i, a.Coprime (u i)) :
    (∏ p : PrimeIndex X P, refWeight p (encodePair u a p)) =
      (∏ i, ((u i).totient:ℝ)⁻¹) * (a.totient:ℝ)⁻¹ := by
  have ax := atom_support hR ha
  have b := decode_weight (owner (T:=X) (P:=P) (fun _ : Unit => a))
  rw [restore_tuple ax] at b
  simp only [Fintype.prod_unique] at b
  rw [← b,← restore_tuple hu,← decode_weight,←prod_mul_distrib,restore_tuple hu]
  refine prod_congr rfl fun p _ => ?_
  have cv := owner_some ax p ()
  change owner (fun _ : Unit => a) p = some () ↔ p.val ∣ a at cv
  cases h : owner (fun _ : Unit => a) p with
  | none =>
    have no : ¬p.val ∣ a := by simp [h] at cv; exact cv
    cases k : owner u p <;> simp [encodePair,refWeight,ordinaryLabel,k,no]
  | some z =>
    have yes : p.val ∣ a := cv.mp h
    cases k : owner u p with
    | none => simp [encodePair,refWeight,ordinaryLabel,k,yes]
    | some i =>
      exact (Nat.not_coprime_of_dvd_of_dvd (mem_filter.mp p.property).2.1.one_lt
        yes ((owner_some hu p i).mp k) (good i)).elim

def refSum (X P : ℕ) (R : ℝ) (z : (ι → ℕ) → ℝ) :=
   ∑ x, quadratic (data X P R z) x * ∏ p, base p (x p).1 (x p).2

set_option maxHeartbeats 1000000 in
theorem ref_expansion (hR : ⌊R⌋₊ ≤ X) (hr : 1 ≤ R) (z : (ι → ℕ) → ℝ) :
    refSum X P R z * (sieveMass P R)^2 =
      ∑ u ∈ support X P, ∑ a ∈ sieveAtoms P R,
        (z u)^2 * ∏ p : PrimeIndex X P, refWeight p (encodePair u a p) := by
  have hp := Scheme11SelbergAux.mass_pos P hr
  unfold refSum
  rw [reference_sum]
  let D := data X P R z
  let m := sieveMass P R
  let f := fun w : Word ι X P => ∏ p, refWeight p (w p)
  have step (w : Word ι X P) :
      quadratic D (fun p => (w p,w p)) * f w =
        ∑ u ∈ support X P, ∑ a ∈ sieveAtoms P R,
          if encodePair u a = w then z u / m * D w * f w else 0 := by
    change data X P R z w * D w * f w = _
    unfold data
    simp only [sum_mul,ite_mul,zero_mul,m]
  change (∑ w : Word ι X P,quadratic D (fun p => (w p,w p)) * f w) * m^2 = _
  simp_rw [step]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_comm,sum_mul]
  simp only [sum_ite_eq,mem_univ,if_true]
  refine sum_congr rfl fun a ha => ?_
  dsimp only [D,f,m]
  rw [data_encoded hR hu ha]
  field_simp

omit [DecidableEq ι] in
theorem weight_nn (u : ι → ℕ) (a : ℕ) (X P : ℕ) :
    0 ≤ ∏ p : PrimeIndex X P, refWeight p (encodePair u a p) := by
  refine prod_nonneg fun p _ => ?_
  have hp : 1 ≤ (p.val:ℝ) := by exact_mod_cast (mem_filter.mp p.property).2.1.one_le
  unfold encodePair refWeight
  split <;> first | exact inv_nonneg.mpr (sub_nonneg.mpr hp) | norm_num

/-- Restore the reference square, allowing for shared primes. -/
theorem compensate (hR : ⌊R⌋₊ ≤ X) (hr : 1 ≤ R)
    (z t : (Fin k → ℕ) → ℝ) (B : ℝ) (hz : ∀ u, z u ^ 2 ≤ B * (t u)^2) (P : ℕ) :
    diagonal z X P * sieveMass P R ≤ refSum X P R z * (sieveMass P R)^2 +
      B * ∑ u ∈ support X P, ∑ a ∈ sieveAtoms P R,
        if ¬(∀ i, a.Coprime (u i)) then
          t u ^ 2 * (∏ i, ((u i).totient:ℝ)⁻¹) * (a.totient:ℝ)⁻¹ else 0 := by
  rw [ref_expansion hR hr,diagonal,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun u hu => ?_
  change _ * (∑ a ∈ sieveAtoms P R, (a.totient:ℝ)⁻¹) ≤ _
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  by_cases h : ∀ i, a.Coprime (u i)
  · rw [if_neg (not_not.mpr h),separated hR hu ha h]
    exact le_of_eq (by ring)
  rw [if_pos h]
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (weight_nn u a X P)))
  have p : 0 ≤ ∏ i, ((u i).totient:ℝ)⁻¹ := prod_nonneg fun _ _ => by positivity
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hz u) p)
    (show 0 ≤ (a.totient:ℝ)⁻¹ by positivity)) ?_
  exact le_of_eq (by ring)

theorem ref_lower (f : Frame (k+2) P N h W) (hr : 1 ≤ R) (hu : R ≤ N) :
    let z := eraseTwo (ι:=Fin k) ⌊N⌋₊ P (pad (bound N) P (tensor (value N h W)))
    (1-5/1000000) * (second P N h W ^ k * first P N h W ^ 4 / sieveMass P R) ≤
      refSum ⌊N⌋₊ P R z := by
  intro z
  let A := first P N h W
  let B := second P N h W
  let v := value N h W
  let m := sieveMass P R
  have pos : 0 < m := Scheme11SelbergAux.mass_pos P hr
  have hz (u) : z u ^ 2 ≤ A^4 * (tensor v u)^2 := by
    have a := fold_two v f.val_nn P (bound N) N u
    refine le_trans (pow_le_pow_left₀ a.1 a.2 2) ?_
    change (A^2 * tensor v u)^2 ≤ _
    exact le_of_eq (by ring)
  have b := compensate (Nat.floor_mono hu) hr z (tensor v) (A^4) hz P
  have e := mul_le_mul_of_nonneg_left (overlap f hr hu) (show 0 ≤ A^4 by positivity)
  have l := mul_le_mul_of_nonneg_right (diagonal_lower f) pos.le
  have t := b.trans (add_le_add le_rfl e)
  change (1-5/1000000) * (B^k*A^4/m) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ pos,← mul_le_mul_iff_left₀ pos]
  change (1-4/1000000) * (B^k*A^4) * m ≤ diagonal z ⌊N⌋₊ P * m at l
  change diagonal z ⌊N⌋₊ P * m ≤ refSum ⌊N⌋₊ P R z * m^2 + A^4 * (1/1000000*(m*B^k)) at t
  linarith only [l,t]

theorem relative_lower {W d : ℕ} (hW : W ≠ 0) (hd : 0 < d)
    (r : Roots (Sites ι) X (preMod W (d+1))) (inj : ∀ p,Function.Injective (r p))
    (hR : ⌊R⌋₊ ≤ X) (hr : 1 ≤ R) {z : (ι → ℕ) → ℝ}
    (hz : Decreasing z X (preMod W (d+1)))
    (cap : 12*((Fintype.card ι:ℝ)+2)^2 ≤ d) :
    let P := preMod W (d+1)
    let c := 12*((Fintype.card ι:ℝ)+2)^2
    (1 - 2*c/d) * refSum X P R z ≤
      modelMean (sifted r none) (fun x => kernel r (data X P R z) x ^ 2) := by
  intro P c
  let D := data X P R z
  obtain ⟨pn,b⟩ := retained hR hr hz
  have hw (x : Assign ι X P) : |quadratic D x| ≤ quadratic D x :=
    (abs_of_nonneg (mul_nonneg (pn _) (pn _))).le
  have del (x : Assign ι X P) (p) :
      quadratic D x ≤ quadratic D (Function.update x p (zeroPair ι)) := by
    have step (f : Label ι × Label ι → Label ι) (hf : f (zeroPair ι) = (none,false)) :
        D (fun q => f (x q)) ≤ D (fun q => f (Function.update x p (zeroPair ι) q)) := by
      refine (b (fun q => f (x q)) p).trans_eq ?_
      congr 1
      funext q
      by_cases e : q = p <;> simp [e,hf]
    exact mul_le_mul (step Prod.fst rfl) (step Prod.snd rfl) (pn _) (pn _)
  have h := (abs_le.mp (square_tail hW hd r inj _ _ hw del cap)).1
  unfold refSum
  linarith only [h]

/-- The opposite direction of the pair estimate used in the window.
No distribution result is used here. -/
theorem pair_floor (hw : J ≠ 0) (f : Frame (k+2) (preMod J (precut (k+2)+1)) N h W)
    {A : Sites (Fin k) → ℕ} (s : System A (preMod J (precut (k+2)+1)))
    (hr : 1 ≤ R) (hu : R ≤ N) :
    let P := preMod J (precut (k+2)+1)
    let T := bound N
    let y := tensor (ι:=Sites (Fin k)) (value N h W)
    (1-ε) * (second P N h W ^ k * first P N h W ^ 4 / sieveMass P R) ≤
      mainForm (coefficients T P y) none (some none) P T R := by
  intro P T y
  obtain ⟨r,law,inj⟩ := roots_exist s ⌊N⌋₊
  obtain ⟨hp,_,h0,cap⟩ := range_cut f.shape.kp
  have e : (Fintype.card (Fin k):ℝ)+2 = ((k+2:ℕ):ℝ) := by simp
  rw [← e] at h0 cap
  rw [centered_main A r law inj (cut_le f.hn) (Nat.floor_mono hu) y]
  have a := relative_lower hw hp r inj (Nat.floor_mono hu) hr (drop_decreasing
    (drop_decreasing (pad_decreasing (f.decreases (ι:=Sites (Fin k)))))) h0
  let B := second P N h W ^ k * first P N h W ^ 4 / sieveMass P R
  have pos : 0 ≤ B := div_nonneg
    (mul_nonneg (pow_nonneg f.second_pos.le _) (by positivity))
    (Scheme11SelbergAux.mass_pos P hr).le
  refine le_trans ?_ a
  refine le_trans (b:=(1-24/1000000) * ((1-5/1000000)*B)) ?_ ?_
  · change (1-ε)*B ≤ _
    unfold ε
    linarith only [pos]
  exact mul_le_mul (sub_le_sub_left cap _) (ref_lower f hr hu)
    (mul_nonneg (by norm_num) pos) (by linarith only [cap])

open Scheme9Isolation Scheme11GroupLimits Scheme12ExplicitFar Scheme12FarAssembly
open Scheme13SiteBounds Scheme13SparseLayouts Scheme13Growth Scheme13BasicRows
open Scheme13Bill Scheme13FarWindow

/-- All three actual arithmetic principal forms of the explicit far test.
Here k is the number of coordinates left after the two marks are erased. -/
def Comparison (ι : Type*) [Fintype ι] [DecidableEq ι] (k P n : ℕ) (h W : ℝ) : Prop :=
  let a := first P n h W
  let b := second P n h W
  let B₀ := b ^ Fintype.card ι
  let B₁ := b ^ (Fintype.card ι - 1) * a^2
  let B₂ := b ^ k * a^4 / sieveMass P (radius n)
  (0 < B₀ ∧ 0 < B₁ ∧ 0 < B₂) ∧
  ((1-ε)*B₀ ≤ d₀ ι P n h W ∧ d₀ ι P n h W ≤ (1+ε)*B₀) ∧
  (∀ i : ι, (1-ε)*B₁ ≤ d₁ P n h W i ∧ d₁ P n h W i ≤ (1+ε)*B₁) ∧
  ((1-ε)*B₂ ≤ d₂ k P n h W ∧ d₂ k P n h W ≤ (1+ε)*B₂)

theorem all_forms {A : ι → ℕ} {n : ℕ} (hw : J ≠ 0) (hk : Fintype.card ι = k+2)
    (f : Frame (Fintype.card ι) (modRad J (Fintype.card ι)) n h W)
    (s : System A (modRad J (Fintype.card ι))) :
    Comparison ι k (modRad J (Fintype.card ι)) n h W := by
  let P := modRad J (Fintype.card ι)
  obtain ⟨r,law,inj⟩ := roots_exist s (bound n)
  obtain ⟨l,u⟩ := mass_and_prime hw f r inj
  have e : ∀ v ∈ support (ι:=ι) (bound n) P, v ∉ support (bound n) P →
      tensor (value n h W) v = 0 := fun _ a b => (b a).elim
  have a := f.first_pos
  have b := f.second_pos
  have g := Scheme11SelbergAux.mass_pos (modRad J (Fintype.card ι)) (cuts f.hn).2.2.1
  refine ⟨⟨by positivity,by positivity,by positivity⟩,?_,?_,?_,hard_form hw hk f s⟩
  · unfold d₀ coeffs
    rw [mass_model le_rfl e r law inj]
    exact l
  · intro i
    unfold d₁ coeffs
    rw [single_model le_rfl e r law inj]
    exact u i
  · rw [hk] at f s ⊢
    let a : ι ≃ Fin (k+2) := Fintype.equivFinOfCardEq hk
    let e := (Scheme13PairModel.canon k).symm.trans a.symm
    have t : radius n ≤ (n:ℝ) := by
      simpa only [radius,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le f.hn.le
        (by norm_num : (9:ℝ)/40 ≤ 1)
    exact pair_floor hw f (system_comp s e) (cuts f.hn).2.2.1 t

/-- The presieve modulus is fixed before the scale is chosen. In
particular the same three comparisons hold throughout the entire tail. -/
theorem good_layout {n : ℕ} {F : Layout d n} (hf : Good F) (hn : n = 2^870) :
    let K := Fintype.card (GridIndex n)
    ∃ J : ℕ, 0 < J ∧ System (slopes F) (modRad J K) ∧ log (modRad J K) ≤ dy 7100 ∧
      ∀ m ≥ tower 40000, Comparison (GridIndex n) (K-2) (modRad J K) m
        (Scheme13Dimensions.scale K) (Scheme13Dimensions.span K) := by
  intro K
  obtain ⟨J,hJ,sys,pre⟩ := small_system hn hf
  have eq : K = 5*n := card_grid n
  have h : (K:ℝ) = 5*dy 870 := by
    rw [eq,hn,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    rfl
  have k := shape h
  have l : 2 ≤ K := by
    have nn : 0 < n := by rw [hn]; exact pow_pos (by decide) _
    omega
  rw [← eq] at pre sys
  refine ⟨J,hJ,sys,pre,fun m hm => all_forms hJ.ne' (Nat.sub_add_cancel l).symm ?_ sys⟩
  exact ⟨k,Nat.cast_nonneg _,log_onset hm,sys.pos,pre,fun p hp hd =>
    prime_dvd_preMod hp hJ.ne' (Or.inr hd)⟩

/-- Explicit two-sided principal-form bounds for all five selections.
Only the step from the principal forms to prime counts needs a
discrepancy hypothesis. -/
theorem selected_comparisons (d : ℕ) (hd : selected d) :
    let n := Scheme12SparseGrid.m
    let K := Fintype.card (GridIndex n)
    ∃ F : Layout d n, Good F ∧ ∃ J : ℕ, 0 < J ∧
      System (slopes F) (modRad J K) ∧ log (modRad J K) ≤ dy 7100 ∧
      ∀ m ≥ tower 40000, Comparison (GridIndex n) (K-2) (modRad J K) m
        (Scheme13Dimensions.scale K) (Scheme13Dimensions.span K) := by
  obtain ⟨F,hF⟩ := layouts_of_selected d hd
  exact ⟨F,hF,good_layout hF rfl⟩

end
end Erdos287.Scheme13Reverse


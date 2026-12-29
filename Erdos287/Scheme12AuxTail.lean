import Erdos287.Scheme12Centered

/-! Accounting for the reference diagonal without discarding
the normalization of the auxiliary divisor sum. -/
namespace Erdos287.Scheme12AuxTail
open Finset Erdos287GapTheory.AffineSieve LocalModel PrimeConditioned Ordinary
open Scheme12AuxModel Scheme12Centered
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P X : ℕ} {R : ℝ} {u v : ι → ℕ} {a b : ℕ}

private theorem atom_support (hR : ⌊R⌋₊ ≤ X) (ha : a ∈ sieveAtoms P R) :
    (fun _ : Unit => a) ∈ support X P := by
  obtain ⟨ba,sq,cp⟩ := mem_filter.mp ha
  have h := (mem_Icc.mp ba).2.trans hR
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => mem_Icc.mpr ⟨(mem_Icc.mp ba).1,h⟩,?_⟩
  simpa using And.intro h (And.intro cp.symm sq)

theorem encode_injective (hR : ⌊R⌋₊ ≤ X) (hu : u ∈ support X P) (hv : v ∈ support X P)
    (ha : a ∈ sieveAtoms P R) (hb : b ∈ sieveAtoms P R)
    (eq : encodePair u a = (encodePair v b : Word ι X P)) : u = v ∧ a = b := by
  refine ⟨owner_inj hu hv (funext fun p => congrArg Prod.fst (congrFun eq p)),?_⟩
  suffices (fun _ : Unit => a) = (fun _ : Unit => b) from congrFun this ()
  apply owner_inj (atom_support hR ha) (atom_support hR hb)
  funext p
  have h : p.val ∣ a ↔ p.val ∣ b := by
    simpa [encodePair] using congrArg Prod.snd (congrFun eq p)
  have g := (owner_some (atom_support hR ha) p ()).trans
    (h.trans (owner_some (atom_support hR hb) p ()).symm)
  cases h₁ : owner (fun _ : Unit => a) p <;> cases h₂ : owner (fun _ : Unit => b) p <;>
    simp_all

theorem data_encoded (hR : ⌊R⌋₊ ≤ X) (hu : u ∈ support X P) (ha : a ∈ sieveAtoms P R)
    (z : (ι → ℕ) → ℝ) : data X P R z (encodePair u a) = z u / sieveMass P R := by
  unfold data
  rw [sum_eq_single_of_mem u hu]
  · rw [sum_eq_single_of_mem a ha,if_pos rfl]
    exact fun b hb ne => if_neg fun e => ne (encode_injective hR hu hu hb ha e).2
  · intro v hv ne
    exact sum_eq_zero fun b hb => if_neg fun e => ne (encode_injective hR hv hu hb ha e).1

theorem ref_bound (hR : ⌊R⌋₊ ≤ X) (hu : u ∈ support X P) (ha : a ∈ sieveAtoms P R) :
    (∏ p : PrimeIndex X P, refWeight p (encodePair u a p)) ≤
      (∏ i, ((u i).totient:ℝ)⁻¹) * (a.totient:ℝ)⁻¹ := by
  have ax := atom_support hR ha
  have b := decode_weight (owner (T:=X) (P:=P) (fun _ : Unit => a))
  rw [restore_tuple ax] at b
  simp only [Fintype.prod_unique] at b
  rw [← b,← restore_tuple hu,← decode_weight,←prod_mul_distrib,restore_tuple hu]
  apply prod_le_prod
  · intro p _
    have hp : 1 ≤ (p.val:ℝ) := by exact_mod_cast (mem_filter.mp p.property).2.1.one_le
    unfold encodePair refWeight
    split <;> first | exact inv_nonneg.mpr (sub_nonneg.mpr hp) | norm_num
  intro p _
  have hp : 1 ≤ (p.val:ℝ) := by exact_mod_cast (mem_filter.mp p.property).2.1.one_le
  have hn : 0 ≤ ((p.val:ℝ)-1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hp)
  have cv := owner_some ax p ()
  change owner (fun _ : Unit => a) p = some () ↔ p.val ∣ a at cv
  cases h : owner (fun _ : Unit => a) p with
  | none =>
    have no : ¬p.val ∣ a := by simp [h] at cv; exact cv
    cases k : owner u p <;> simp [encodePair,refWeight,ordinaryLabel,k,no]
  | some z =>
    have yes : p.val ∣ a := cv.mp h
    cases k : owner u p <;> simp [encodePair,refWeight,ordinaryLabel,k,yes,mul_nonneg hn hn]

set_option maxHeartbeats 1000000 in
theorem reference_bound (hR : ⌊R⌋₊ ≤ X) (z : (ι → ℕ) → ℝ) :
    (∑ x, quadratic (data X P R z) x * ∏ p, base p (x p).1 (x p).2) ≤
      diagonal z X P / sieveMass P R := by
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
  change (∑ w : Word ι X P,quadratic D (fun p => (w p,w p)) * f w) ≤ _
  simp_rw [step]
  rw [sum_comm,diagonal,Finset.sum_div]
  refine sum_le_sum fun u hu => ?_
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,if_true]
  calc
    _ ≤ ∑ a ∈ sieveAtoms P R, (z u / m)^2 *
        ((∏ i, ((u i).totient:ℝ)⁻¹) * (a.totient:ℝ)⁻¹) := by
      refine sum_le_sum fun a ha => ?_
      dsimp only [D,f]
      rw [data_encoded hR hu ha,sq]
      exact mul_le_mul_of_nonneg_left (ref_bound hR hu ha) (mul_self_nonneg _)
    _ = _ := by
      rw [←mul_sum,←mul_sum]
      change (z u / m)^2 * (_ * m) = _ / m
      by_cases h : m = 0
      · simp [h]
      field_simp

private theorem remove_prime (hu : u ∈ support X P) (p : PrimeIndex X P) :
    ∃ v ∈ support X P, (∀ i, v i ∣ u i) ∧ owner v = Function.update (owner u) p none := by
  let z : Labels ι X P := Function.update (owner u) p none
  let v := decode z
  have dv (i : ι) : v i ∣ u i := by
    rw [← restore hu i]
    apply prod_dvd_prod_of_subset _ _ id
    intro q hq
    let r : PrimeIndex X P := ⟨q,assigned_good z i hq⟩
    have h := (mem_assigned z r i).mp hq
    apply (mem_assigned _ r i).mpr
    by_cases k : r = p
    · simp [z,k] at h
    · simpa [z,k] using h
  have hv : v ∈ support X P := by
    obtain ⟨b,m,c,s⟩ := mem_filter.mp hu
    have a (i : ι) := mem_Icc.mp (Fintype.mem_piFinset.mp b i)
    have all := prod_dvd_prod_of_dvd (s:=univ) v u fun i _ => dv i
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos (dv i) (a i).1,(Nat.le_of_dvd (a i).1 (dv i)).trans (a i).2⟩,
      (Nat.le_of_dvd (prod_pos fun i _ => (a i).1) all).trans m,
      c.of_dvd_left all,s.squarefree_of_dvd all⟩
  exact ⟨v,hv,dv,decode_injective (restore_tuple hv)⟩

private theorem stable (hR : ⌊R⌋₊ ≤ X) (hu : u ∈ support X P) (ha : a ∈ sieveAtoms P R)
    (p : PrimeIndex X P) :
    ∃ v ∈ support X P, ∃ b ∈ sieveAtoms P R,
      encodePair v b = Function.update (encodePair u a) p (none,false) := by
  obtain ⟨v,hv,_,ev⟩ := remove_prime hu p
  obtain ⟨b,hb,dv,eb⟩ := remove_prime (atom_support hR ha) p
  obtain ⟨ba,sq,cp⟩ := mem_filter.mp ha
  have m := (mem_Icc.mp ba)
  refine ⟨v,hv,b (),mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Nat.pos_of_dvd_of_pos (dv ()) m.1,(Nat.le_of_dvd m.1 (dv ())).trans m.2⟩,
    sq.squarefree_of_dvd (dv ()),cp.of_dvd_right (dv ())⟩,?_⟩
  funext q
  have h := (owner_some hb q ()).symm
  rw [eb] at h
  by_cases e : q = p
  · subst q; simp [encodePair,ev,h]
  · simp [encodePair,ev,h,e,owner_some (atom_support hR (mem_filter.mpr ⟨ba,sq,cp⟩))]

theorem data_majorant (hR : ⌊R⌋₊ ≤ X) {B : ℝ}
    {z : (ι → ℕ) → ℝ} (hz : ∀ u ∈ support X P, |z u| ≤ B) :
    let D := data X P R (fun _ : ι → ℕ => B)
    (∀ w, |data X P R z w| ≤ D w) ∧
    (∀ w p, D w ≤ D (Function.update w p (none,false))) := by
  intro D
  have pos : 0 ≤ sieveMass P R := sum_nonneg fun _ _ => by positivity
  have point (w : Word ι X P) : |data X P R z w| ≤ D w := by
    unfold data D
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_))
    split
    · rw [abs_div,abs_of_nonneg pos]
      exact div_le_div_of_nonneg_right (hz v hv) pos
    · simp
  refine ⟨point,fun w p => ?_⟩
  by_cases ex : ∃ u ∈ support X P, ∃ a ∈ sieveAtoms P R, encodePair u a = w
  · obtain ⟨u,hu,a,ha,rfl⟩ := ex
    obtain ⟨v,hv,b,hb,eq⟩ := stable hR hu ha p
    unfold D
    rw [← eq,data_encoded hR hu ha,data_encoded hR hv hb]
  · push Not at ex
    refine le_trans ?_ ((abs_nonneg _).trans (point _))
    exact le_of_eq (sum_eq_zero fun v hv => sum_eq_zero fun b hb => if_neg (ex v hv b hb))

theorem kernel_upper {W d : ℕ} (hW : W ≠ 0) (hd : 0 < d)
    (r : Roots (Sites ι) X (preMod W (d+1))) (inj : ∀ p,Function.Injective (r p))
    (hR : ⌊R⌋₊ ≤ X) {B : ℝ} {z : (ι → ℕ) → ℝ}
    (hz : ∀ u ∈ support X (preMod W (d+1)), |z u| ≤ B)
    (cap : 12*((Fintype.card ι:ℝ)+2)^2 ≤ d) :
    let P := preMod W (d+1)
    let c := 12*((Fintype.card ι:ℝ)+2)^2
    modelMean (sifted r none) (fun x => kernel r (data X P R z) x ^ 2) ≤
      diagonal z X P / sieveMass P R +
      2*c/d * (diagonal (fun _ : ι → ℕ => B) X P / sieveMass P R) := by
  intro P c
  let D := data X P R (fun _ : ι → ℕ => B)
  obtain ⟨a,b⟩ := data_majorant hR hz
  have pn (w) : 0 ≤ D w := (abs_nonneg _).trans (a w)
  have hw (x) : |quadratic (data X P R z) x| ≤ quadratic D x := by
    rw [quadratic,abs_mul]
    exact mul_le_mul (a _) (a _) (abs_nonneg _) (pn _)
  have del (x : Assign ι X P) (p) :
      quadratic D x ≤ quadratic D (Function.update x p (zeroPair ι)) := by
    have step (f : Label ι × Label ι → Label ι) (hf : f (zeroPair ι) = (none,false)) :
        D (fun q => f (x q)) ≤ D (fun q => f (Function.update x p (zeroPair ι) q)) := by
      refine (b (fun q => f (x q)) p).trans_eq ?_
      congr 1
      funext q
      by_cases e : q = p <;> simp [e,hf]
    exact mul_le_mul (step Prod.fst rfl) (step Prod.snd rfl) (pn _) (pn _)
  have h := (abs_le.mp (square_tail hW hd r inj _ _ hw del cap)).2
  refine (sub_le_iff_le_add'.mp h).trans (add_le_add (reference_bound hR z) ?_)
  exact mul_le_mul_of_nonneg_left (reference_bound hR _) (by positivity)

end
end Erdos287.Scheme12AuxTail

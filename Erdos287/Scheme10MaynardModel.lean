import Erdos287GapTheory.ModelComparison

/-! The two normalized algebraic moments, uniformly for varying trees. -/
namespace Erdos287GapTheory.AffineSieve
open Finset Filter LocalModel Transfer Maynard.Cube
open scoped Topology Classical
noncomputable section
set_option maxRecDepth 4000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T P : ℕ}

private theorem support_reindex (e : Fin 400 ≃ ι) (r : ι → ℕ) :
    r ∘ e ∈ support T P ↔ r ∈ support T P := by
  have hp : (∏ i, (r ∘ e) i) = ∏ j, r j := Equiv.prod_comp e r
  simp only [support,mem_filter,Fintype.mem_piFinset,hp]
  refine and_congr ?_ Iff.rfl
  exact (e.surjective.forall (p:=fun a => r a ∈ Icc 1 T)).symm

private theorem reindex_Z (e : Fin 400 ≃ ι) (roots : Roots ι T P)
    (f : (Fin 400 → ℕ) → ℝ) (x : Sample T P) :
    Z roots (fun r => f (r ∘ e)) x =
      Z (fun p => roots p ∘ e) f x := by
  unfold Z
  refine sum_bij (fun r _ => r ∘ e) (fun r hr => (support_reindex e r).mpr hr) ?_ ?_ ?_
  · intro a _ b _ he
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact congrFun he i
  · intro b hb
    have eq : (b ∘ e.symm) ∘ e = b := funext fun i => congrArg b (e.symm_apply_apply i)
    exact ⟨b ∘ e.symm,(support_reindex e _).mp (eq.symm ▸ hb),eq⟩
  · intro a _
    have ha : (∏ i, (((a ∘ e) i).totient:ℝ)) = ∏ j, ((a j).totient:ℝ) :=
      Equiv.prod_comp e (fun j => ((a j).totient:ℝ))
    rw [ha]
    exact congrArg (_ * ·) (Equiv.prod_comp e (centeredData roots a x)).symm

theorem testF_tree_bound {R : ℝ} (hR : 1 < R) (e : Fin 400 ≃ ι)
    {r : ι → ℕ} (hr : r ∈ support ⌊R⌋₊ P) :
    |testF (logPoint R (r ∘ e))| ≤ 10^61 := by
  have cube : inCube (logPoint R (r ∘ e)) := by
    intro i
    obtain ⟨a,b⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hr).1 (e i))
    have ha : (1:ℝ) ≤ r (e i) := by exact_mod_cast a
    exact ⟨div_nonneg (Real.log_nonneg ha) (Real.log_pos hR).le,
      (div_le_one (Real.log_pos hR)).mpr
        (Real.log_le_log (by simp only [Function.comp_apply]; linarith) ((Nat.le_floor_iff (by linarith : 0≤R)).mp b))⟩
  simpa only [Function.update_eq_self] using
    (Slice.witness_slice_400 _ cube 0 (cube 0)).value

private def discr (P : ℕ) (R : ℝ) :=
  ((2+Real.log P)*Real.exp 4)*(1+Real.log P)^2/Real.log R

private theorem uniform_discr {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0<W → (W:ℝ) ≤ (Real.log N)^4 →
      discr (preMod W (smallCut N)) ((N:ℝ)^(489/2000:ℝ)) ≤ ε := by
  let c := ε * (489/2000) / (7 * Real.exp 4 * 6^2)
  have hc : 0 < c := by unfold c; positivity
  have hl := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (show (0:ℝ)<1 by norm_num)).bound hc
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hn
  filter_upwards [hlog.eventually hl,hlog.eventually_ge_atTop 1,
      (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 1,
      eventually_gt_atTop (1:ℕ)] with N hb h₁ h₂ hN
  intro W hw hW
  let P := preMod W (smallCut N)
  let x := Real.log (Real.log N)
  change 1 ≤ Real.log N at h₁
  change 1 ≤ x at h₂
  have hlN : 0 < Real.log N := by linarith
  have hx : 0 < x := by linarith
  have hP : 0<P := Nat.mul_pos (prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp)
    (primorial_pos _)
  have lp : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast hP)
  have hr := Real.log_le_log (by exact_mod_cast hP : 0 < (P:ℝ))
    (preMod_bound hw h₁ hW).2
  rw [Real.log_rpow hlN] at hr
  change Real.log P ≤ 21/5*x at hr
  have hh : x^3 ≤ c * Real.log N := by
    change ‖x^(3:ℝ)‖ ≤ c * ‖(Real.log N)^(1:ℝ)‖ at hb
    rw [Real.rpow_one,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hlN,abs_of_pos (pow_pos hx _)] at hb
    exact hb
  unfold discr
  rw [Real.log_rpow (by exact_mod_cast (show 0 < N by omega) : 0 < (N:ℝ))]
  apply (div_le_iff₀ (by positivity : 0 < (489/2000:ℝ)*Real.log N)).mpr
  calc
    _ ≤ ((7*x)*Real.exp 4)*(6*x)^2 := by
      change ((2+Real.log P)*Real.exp 4)*(1+Real.log P)^2 ≤ _
      gcongr <;> linarith
    _ = (7*Real.exp 4*6^2)*x^3 := by ring
    _ ≤ (7*Real.exp 4*6^2)*(c*Real.log N) := by gcongr
    _ = _ := by unfold c; field_simp

private theorem atom_mass (P : ℕ) (R L : ℝ) :
    (∑ a : sieveAtoms P R, (a.val.totient:ℝ)⁻¹ / L) = sieveMass P R / L := by
  rw [← sum_div]
  congr 1
  exact Finset.sum_attach (sieveAtoms P R) (fun n => (n.totient:ℝ)⁻¹)

private theorem uniform_error (k : ℕ) {A C ε : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0<W → (W:ℝ) ≤ (Real.log N)^4 →
    ∀ d : ℕ, 0 < d → smallCut N = d+1 →
      let P := preMod W (d+1)
      let R := (N:ℝ)^(489/2000:ℝ)
      let L := residueDensity P*Real.log R
      (sieveMass P R / L)^k * (A / d) + abelError k P R C ≤ ε := by
  let B := ∑ j∈range k,(2:ℝ)^j
  have hb : 0 ≤ B := by unfold B; positivity
  let τ := min 1 (ε / (2*(B*C+1)))
  have ht : 0 < τ := by unfold τ; positivity
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hn)
  filter_upwards [uniform_discr ht, eventually_gt_atTop (1:ℕ),
    hlog.eventually_ge_atTop (10 * (2 + (2:ℝ)^k * A / (ε/2)))] with N h hN hsize
  intro W hw hW d hd hcut P R L
  have hp : 0<P := Nat.mul_pos (prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp)
    (primorial_pos _)
  have hr : 1<R := Real.one_lt_rpow (by exact_mod_cast hN) (by norm_num)
  have hl : 0<L := mul_pos (div_pos (by exact_mod_cast Nat.totient_pos.mpr hp)
    (by exact_mod_cast hp)) (Real.log_pos hr)
  have hdisc : discr P R ≤ τ := by
    unfold P R
    rw [← hcut]
    exact h W hw hW
  have hdn : 0 ≤ discr P R := by
    have logP := Real.log_nonneg (show (1:ℝ) ≤ P by exact_mod_cast hp)
    have logR := Real.log_pos hr
    unfold discr
    positivity
  have hmass : sieveMass P R / L ≤ 2 := by
    have h0 := sieve_cdf hp hr zero_le_one
    rw [Real.rpow_one] at h0
    have hs : |sieveMass P R / L - 1| ≤ 1 :=
      h0.trans (hdisc.trans (min_le_left _ _))
    linarith [(abs_le.mp hs).2]
  have m0 : 0 ≤ sieveMass P R / L := by unfold sieveMass; positivity
  have hσ : (2:ℝ)^k*A / (ε/2) ≤ d := by
    have ff := Nat.lt_floor_add_one (Real.log (Real.log N)/10)
    change _ < (smallCut N : ℝ) + 1 at ff
    rw [hcut,Nat.cast_add,Nat.cast_one] at ff
    change 10*(2+(2:ℝ)^k*A/(ε/2)) ≤ Real.log (Real.log N) at hsize
    linarith only [ff,hsize]
  have hleft : (sieveMass P R / L)^k*(A/d) ≤ ε/2 := calc
    _ ≤ (2:ℝ)^k*(A/d) := by gcongr
    _ ≤ ε/2 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (d:ℝ)),mul_comm (ε/2)]
      exact (div_le_iff₀ (by positivity : 0 < ε/2)).mp hσ
  have hright : abelError k P R C ≤ ε/2 := by
    unfold abelError
    dsimp only
    rw [atom_mass]
    change (∑ j∈range k,(sieveMass P R / L)^j)*(discr P R * C) ≤ ε/2
    calc
      _ ≤ B*(discr P R*C) := by unfold B; gcongr
      _ ≤ discr P R * (B*C+1) := by nlinarith
      _ ≤ ε/2 := by
        have hu := (le_div_iff₀ (by positivity : 0<2*(B*C+1))).mp
          (hdisc.trans (min_le_right _ _))
        linarith only [hu]
  linarith only [hleft,hright]

private theorem uniform_principal (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (Real.log N)^4 →
    let R := (N:ℝ)^(489/2000:ℝ)
    let P := preMod W (smallCut N)
    let L := residueDensity P*Real.log R
    let f := fun r : Fin 400 → ℕ => testF (logPoint R r)
    ∀ roots : Roots (Fin 400) ⌊R⌋₊ P, (∀ p,Function.Injective (roots p)) →
       |modelMean full (fun x => Z roots f x^2)/L^400-realI| ≤ ε ∧
       ∀ i, |modelMean (sifted roots i) (fun x => Z roots f x^2)/L^401-realJ i| ≤ ε := by
  obtain ⟨C,hC,b₀⟩ := ordinary_model_to_I
  choose B hB b₁ using prime_model_to_J
  let A₀ := (10^61:ℝ)^2*(160000*Real.exp 160000+79800)
  let A₁ := (10^61:ℝ)^2*(319200*Real.exp 319200+160801)
  have ha₀ : 0 ≤ A₀ := by unfold A₀; positivity
  have ha₁ : 0 ≤ A₁ := by unfold A₁; positivity
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hn)
  filter_upwards [uniform_error 400 ha₀ hC he,
    eventually_all.mpr (fun i => uniform_error 401 ha₁ (hB i) he),
    hlog.eventually_ge_atTop 20, eventually_gt_atTop (1:ℕ)] with N ho hi hl hN
  intro W hw hW
  have hcut : 2 ≤ smallCut N := by
    change 20 ≤ Real.log (Real.log N) at hl
    exact Nat.le_floor (by norm_num;linarith)
  obtain ⟨d,hd,eq⟩ : ∃ d : ℕ, 0 < d ∧ smallCut N = d+1 :=
    ⟨smallCut N - 1,by omega,by omega⟩
  have hR : 1 < (N:ℝ)^(489/2000:ℝ) := Real.one_lt_rpow (by exact_mod_cast hN) (by norm_num)
  rw [eq]
  intro R P L f roots inj
  constructor
  · refine (b₀ hw.ne' hd hR roots inj).trans ?_
    simpa only [A₀,mul_div_assoc] using ho W hw hW d hd eq
  · intro i
    refine (b₁ i hw.ne' hd hR roots inj).trans ?_
    simpa only [A₁,mul_div_assoc] using hi i W hw hW d hd eq

/-- Uniform in the varying 400-site tree, including any indexing of its forms.
The estimate uses the finite model comparison with the true cube integrals. -/
theorem models_for_indices {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (k : ℕ) (q : ℕ→ℕ) (W : ℕ), 0<W →
    Constellation.lcmSet (Constellation.D q k) ∣ W → (W:ℝ) ≤ (Real.log N)^4 →
    ∀ e : Fin 400 ≃ ↥(Constellation.D q k),
    let R := (N:ℝ)^(489/2000:ℝ)
    let P := preMod W (smallCut N)
    let L := residueDensity P*Real.log R
    let y := fun r : Constellation.D q k → ℕ => testF (logPoint R (r ∘ e))
    let l := coefficients ⌊R⌋₊ P y
    (∀ r ∈ support ⌊R⌋₊ P, |y r| ≤ 10^61) ∧
    |algebraic l ordinaryKernel ⌊R⌋₊ P / L^400 - realI| ≤ ε ∧
    ∀ i, |algebraic l (primeKernel (e i)) ⌊R⌋₊ P / L^401 - realJ i| ≤ ε := by
  filter_upwards [uniform_principal ε hε, eventually_gt_atTop (1:ℕ)] with N h hN
  intro k q W hw hd hW e R P L y l
  have hR : 1 < R := Real.one_lt_rpow (by exact_mod_cast hN) (by norm_num)
  obtain ⟨roots,_,inj,ordinary,prime⟩ :=
    tree_models (T:=⌊R⌋₊) (D₀:=smallCut N) hw.ne' hd y
  let f := fun r : Fin 400 → ℕ => testF (logPoint R r)
  let ρ : Roots (Fin 400) ⌊R⌋₊ P := fun p => roots p ∘ e
  have hz : (fun x => Z roots y x ^ 2) = (fun x => Z ρ f x ^ 2) :=
    funext fun x => congrArg (· ^ (2:ℕ)) (reindex_Z e roots f x)
  obtain ⟨o,p⟩ := h W hw hW ρ (fun v => (inj v).comp e.injective)
  refine ⟨fun r hr => testF_tree_bound (P:=P) (r:=r) hR e hr,?_,?_⟩
  · unfold l
    rw [← ordinary,hz]
    exact o
  · intro i
    unfold l
    rw [← prime (e i),hz]
    exact p i

/-- Uniform in the varying 400-site tree, including any indexing of its forms.
The estimate uses the finite model comparison with the true cube integrals. -/
theorem model400 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ→ℕ) (W : ℕ), 0<W →
    Constellation.lcmSet (Constellation.D q 399) ∣ W → (W:ℝ) ≤ (Real.log N)^4 →
    ∀ e : Fin 400 ≃ ↥(Constellation.D q 399),
    let R := (N:ℝ)^(489/2000:ℝ)
    let P := preMod W (smallCut N)
    let L := residueDensity P*Real.log R
    let y := fun r : Constellation.D q 399 → ℕ => testF (logPoint R (r ∘ e))
    let l := coefficients ⌊R⌋₊ P y
    (∀ r ∈ support ⌊R⌋₊ P, |y r| ≤ 10^61) ∧
    |algebraic l ordinaryKernel ⌊R⌋₊ P / L^400 - realI| ≤ ε ∧
    ∀ i, |algebraic l (primeKernel (e i)) ⌊R⌋₊ P / L^401 - realJ i| ≤ ε := by
  filter_upwards [models_for_indices hε] with N h
  exact h 399

end
end Erdos287GapTheory.AffineSieve

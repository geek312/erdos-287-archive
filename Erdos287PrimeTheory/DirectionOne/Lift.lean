import Erdos287PrimeTheory.DirectionOne.Characters
import Erdos287PrimeTheory.CaiLuTransfer

/-! Orthogonality and exact conductor lifting for the affine triprime count. -/
namespace Erdos287PrimeTheory.Chen
open Finset OAI.LargePrimeGaps
open scoped Classical
noncomputable section

private theorem switchTarget_coprime {j : ℕ} (hj : 0 < j) : (2*j-1).Coprime (4*j) := by
  have h : (2*j-1).Coprime (2*j) := by
    nth_rw 2 [show 2*j = (2*j-1)+1 by omega]
    exact Nat.coprime_self_add_right.mpr (by simp)
  have ho : (2*j-1).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  rw [show 4*j = 2*(2*j) by ring]
  exact ho.mul_right h

private theorem row_count_eq (N j : ℕ) (a : ℕ × ℕ) :
    switch_prime_row N j a.1 a.2 =
      (rowPrimes N a).filter (fun v => a.1*a.2*v%(4*j) = 2*j-1) := by
  ext v
  simp [switch_prime_row,rowPrimes,and_assoc]

private theorem principal_apply {q n : ℕ} :
    (1 : DirichletCharacter ℂ q) (n : ZMod q) = if n.Coprime q then 1 else 0 := by
  by_cases h : n.Coprime q
  · rw [if_pos h,MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr h)]
  · rw [if_neg h]
    exact MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime n q).mp hu))

theorem maskedSwitchedSum_principal (N q : ℕ) :
    maskedSwitchedSum N 1 (1 : DirichletCharacter ℂ q) = (principalMass N q : ℂ) := by
  unfold maskedSwitchedSum principalMass
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro a _
  simp only [Nat.coprime_one_right_eq_true,if_true,principal_apply]
  by_cases h : (a.1*a.2).Coprime q
  · simp only [if_pos h,one_mul,Complex.ofReal_natCast,sum_boole]
  · simp only [if_neg h,zero_mul,Complex.ofReal_zero]

/-- The affine residue and the modulus-four restriction are included before characters
are expanded. -/
theorem switched_character_orthogonality (N j : ℕ) (hj : Odd j) :
    (∑ χ : DirichletCharacter ℂ (4*j), χ ((↑(2*j-1) : ZMod (4*j))⁻¹) *
      maskedSwitchedSum N 1 χ) = ((4*j).totient : ℂ)*(switchAP N j : ℂ) := by
  have hjp : 0 < j := by obtain ⟨k,h⟩ := hj; omega
  have hq : 0 < 4*j := by omega
  have : NeZero (4*j) := ⟨hq.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime (2*j-1) (4*j)).mpr (switchTarget_coprime hjp)
  have eq (n : ℕ) : (↑(2*j-1) : ZMod (4*j)) = (n : ZMod (4*j)) ↔ n%(4*j)=2*j-1 := by
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (by omega)]
    exact eq_comm
  simp only [maskedSwitchedSum,Nat.coprime_one_right_eq_true,if_true,Finset.mul_sum]
  rw [sum_comm,switchAP_eq_sum_rows N j hj,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_comm,row_count_eq,natCast_card_filter,mul_sum]
  apply sum_congr rfl
  intro v _
  have e (χ : DirichletCharacter ℂ (4*j)) :
      χ ((↑(2*j-1) : ZMod (4*j))⁻¹) * (χ (↑(a.1*a.2 : ℕ) : ZMod (4*j))*χ (v : ZMod (4*j))) =
        χ ((↑(2*j-1) : ZMod (4*j))⁻¹)*χ (↑(a.1*a.2*v : ℕ) : ZMod (4*j)) := by
    rw [Nat.cast_mul (a.1*a.2),map_mul]
  simp only [e,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,eq]
  split_ifs <;> simp

/-- Exact cofactor mask for an imprimitive character, including shared prime
divisors of its conductor and the cofactor. -/
theorem primitive_apply_mask {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ (n : ZMod q) =
      if n.Coprime (q/χ.conductor) then χ.primitiveCharacter (n : ZMod χ.conductor) else 0 := by
  have mult := Nat.mul_div_cancel' χ.conductor_dvd_level
  by_cases hn : n.Coprime q
  · have hco := hn.coprime_dvd_right (Nat.div_dvd_of_dvd χ.conductor_dvd_level)
    rw [if_pos hco]
    simpa only [Int.cast_natCast] using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  · have zero := χ.map_nonunit (a := (n : ZMod q)) (fun hu => hn ((ZMod.isUnit_iff_coprime n q).mp hu))
    rw [zero]
    split_ifs with hco
    · symm
      apply MulChar.map_nonunit
      intro hu
      have hcd := (ZMod.isUnit_iff_coprime n χ.conductor).mp hu
      exact hn (mult ▸ hcd.mul_right hco)
    · rfl

theorem maskedSwitchedSum_lift (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    maskedSwitchedSum N 1 χ = maskedSwitchedSum N (q/χ.conductor) χ.primitiveCharacter := by
  unfold maskedSwitchedSum
  simp only [Nat.coprime_one_right_eq_true,if_true]
  apply sum_congr rfl
  intro a _
  rw [primitive_apply_mask χ (a.1*a.2)]
  by_cases hc : (a.1*a.2).Coprime (q/χ.conductor)
  · simp only [if_pos hc]
    congr 1
    exact sum_congr rfl (fun v _ => primitive_apply_mask χ v)
  · simp [hc]

private theorem nonprincipal_conductor_sum (N q : ℕ) (hq : 0 < q) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
      ‖maskedSwitchedSum N 1 χ‖) ≤
      ∑ d ∈ q.divisors, maskedPrimitiveMass N (q/d) d := by
  let f : DirichletCharacter ℂ q → Sigma (DirichletCharacter ℂ) := fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
  let g : Sigma (DirichletCharacter ℂ) → DirichletCharacter ℂ q := fun x =>
    if h : x.1 ∣ q then DirichletCharacter.changeLevel h x.2 else 1
  have left (χ : DirichletCharacter ℂ q) : g (f χ) = χ := by
    dsimp [g,f]
    rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
  have inj : Function.Injective f := by
    intro χ ψ h
    simpa only [left] using congrArg g h
  let S := q.divisors.sigma (fun d =>
    (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.IsPrimitive ∧ χ ≠ 1))
  let T := (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)
  have incl : T.image f ⊆ S := by
    rintro _ h
    obtain ⟨χ,hχ,rfl⟩ := mem_image.mp h
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,hq.ne'⟩,
      mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive,
        fun he => (mem_filter.mp hχ).2 ((primitiveCharacter_eq_one_iff hq χ).mp he)⟩⟩
  calc
    _ = ∑ x ∈ T.image f, ‖maskedSwitchedSum N (q/x.1) x.2‖ := by
      rw [sum_image (fun _ _ _ _ he => inj he)]
      exact sum_congr rfl (fun χ _ => congrArg norm (maskedSwitchedSum_lift N χ))
    _ ≤ ∑ x ∈ S, ‖maskedSwitchedSum N (q/x.1) x.2‖ :=
      sum_le_sum_of_subset_of_nonneg incl (fun x _ _ => norm_nonneg _)
    _ = _ := by rw [Finset.sum_sigma]; rfl


set_option maxHeartbeats 1600000 in
theorem switched_deviation_conductors (N j : ℕ) (hj : Odd j) :
    |(switchAP N j : ℝ) - principalMass N (4*j)/(4*j).totient| ≤
      (∑ d ∈ (4*j).divisors, maskedPrimitiveMass N (4*j/d) d)/(4*j).totient := by
  let q := 4*j
  let c := 2*j-1
  have hjp : 0 < j := by obtain ⟨u,h⟩ := hj; omega
  have hq : 0 < q := by dsimp [q]; omega
  have : NeZero q := ⟨hq.ne'⟩
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  let F := fun χ : DirichletCharacter ℂ q => χ ((c : ZMod q)⁻¹)*maskedSwitchedSum N 1 χ
  let T := (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)
  have hu : IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr (switchTarget_coprime hjp)
  have hi : IsUnit ((c : ZMod q)⁻¹) := by
    obtain ⟨u,hu⟩ := hu
    rw [←hu,ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have hprin : F 1 = (principalMass N q : ℂ) := by
    dsimp only [F]
    rw [MulChar.one_apply hi,one_mul,maskedSwitchedSum_principal]
  have hT : T = Finset.univ.erase 1 := by ext χ; simp [T]
  have hsum : (∑ χ ∈ T, F χ) =
      (((q.totient : ℝ)*((switchAP N j : ℝ)-principalMass N q/q.totient) : ℝ) : ℂ) := by
    have ho := switched_character_orthogonality N j hj
    change (∑ χ, F χ) = (q.totient : ℂ)*(switchAP N j : ℂ) at ho
    rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ q)),← hT,hprin] at ho
    have hz : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_div,mul_sub,mul_div_cancel₀ _ hz]
    exact eq_sub_of_add_eq ho
  apply (le_div_iff₀ hp).mpr
  calc
    _ = ‖∑ χ ∈ T, F χ‖ := by
      rw [hsum,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hp,mul_comm]
    _ ≤ ∑ χ ∈ T, ‖F χ‖ := norm_sum_le ..
    _ ≤ ∑ χ ∈ T, ‖maskedSwitchedSum N 1 χ‖ := by
      apply sum_le_sum
      intro χ _
      rw [show ‖F χ‖ = ‖χ ((c : ZMod q)⁻¹)‖ * ‖maskedSwitchedSum N 1 χ‖ from norm_mul ..]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    _ ≤ _ := by
      convert nonprincipal_conductor_sum N q hq using 1
      apply sum_congr _ (fun _ _ => rfl)
      ext χ
      simp [T]

/-- Reindexing never counts a conductor/cofactor twice. This works for an arbitrary
set of odd indices, so any smaller sifting level may use the same global bound. -/
theorem switched_lift_majorant (N Q : ℕ) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, Odd j ∧ 4*j ≤ Q) :
    (∑ j ∈ J, |(switchAP N j : ℝ)-principalMass N (4*j)/(4*j).totient|) ≤
      ∑ m ∈ Icc 1 Q, (1/(m.totient : ℝ))*
        ∑ d ∈ Icc 1 Q, maskedPrimitiveMass N m d/d.totient := by
  let S := J.sigma fun j => (4*j).divisors
  let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (4*p.1/p.2,p.2)
  let H := fun m d : ℕ => (1/(m.totient : ℝ))*(maskedPrimitiveMass N m d/d.totient)
  have facts {j d : ℕ} (hj : j ∈ J) (hd : d ∈ (4*j).divisors) :
      0 < d ∧ 0 < 4*j/d ∧ 4*j/d*d = 4*j ∧ d ≤ Q ∧ 4*j/d ≤ Q := by
    have dvd := (Nat.mem_divisors.mp hd).1
    have hn := (Nat.mem_divisors.mp hd).2
    have hjQ := (hJ j hj).2
    have hdp := Nat.pos_of_mem_divisors hd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dvd
    exact ⟨hdp,Nat.div_pos hle hdp,Nat.div_mul_cancel dvd,hle.trans hjQ,(Nat.div_le_self ..).trans hjQ⟩
  have inj : Set.InjOn f (S : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨j,d⟩ h ⟨j',d'⟩ h' he
    have h1 := mem_sigma.mp h
    have h2 := mem_sigma.mp h'
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    change d = d' at he2
    subst d'
    change 4*j/d = 4*j'/d at he1
    have heq := congrArg (fun x => x*d) he1
    have hh := (facts h1.1 h1.2).2.2.1
    have hh' := (facts h2.1 h2.2).2.2.1
    dsimp at heq hh hh'
    congr 1
    omega
  have incl : S.image f ⊆ Icc 1 Q ×ˢ Icc 1 Q := by
    rintro _ hi
    obtain ⟨⟨j,d⟩,h,rfl⟩ := mem_image.mp hi
    obtain ⟨hj,hd⟩ := mem_sigma.mp h
    obtain ⟨hdp,hmp,_,hdQ,hmQ⟩ := facts hj hd
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hmp,hmQ⟩,mem_Icc.mpr ⟨hdp,hdQ⟩⟩
  calc
    _ ≤ ∑ j ∈ J, ∑ d ∈ (4*j).divisors, H (4*j/d) d := by
      apply sum_le_sum
      intro j hj
      apply (switched_deviation_conductors N j (hJ j hj).1).trans
      rw [sum_div]
      apply sum_le_sum
      intro d hd
      obtain ⟨hdp,hmp,hm,_,_⟩ := facts hj hd
      have hp1 : 0 < ((4*j/d).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hmp
      have hp2 : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hdp
      have hphi := Nat.totient_super_multiplicative (4*j/d) d
      rw [hm] at hphi
      have hp : ((4*j/d).totient : ℝ)*d.totient ≤ (4*j).totient := by exact_mod_cast hphi
      calc
        _ ≤ maskedPrimitiveMass N (4*j/d) d / (((4*j/d).totient : ℝ)*d.totient) :=
          div_le_div_of_nonneg_left (maskedPrimitiveMass_nonneg ..) (mul_pos hp1 hp2) hp
        _ = _ := by dsimp [H]; ring
    _ = ∑ p ∈ S.image f, H p.1 p.2 := by
      rw [sum_image (fun _ h _ h' he => inj h h' he),Finset.sum_sigma]
    _ ≤ ∑ p ∈ Icc 1 Q ×ˢ Icc 1 Q, H p.1 p.2 :=
      sum_le_sum_of_subset_of_nonneg incl (fun p _ _ => mul_nonneg (by positivity)
        (div_nonneg (maskedPrimitiveMass_nonneg ..) (Nat.cast_nonneg _)))
    _ = _ := by rw [sum_product]; simp only [H,mul_sum]

theorem oddSwitchModuli_lift (N b Q : ℕ) (hQ : ∀ j ∈ oddSwitchModuli b N, 4*j ≤ Q) :
    (∑ j ∈ oddSwitchModuli b N, |(switchAP N j : ℝ)-principalMass N (4*j)/(4*j).totient|) ≤
      ∑ m ∈ Icc 1 Q, (1/(m.totient : ℝ))*
        ∑ d ∈ Icc 1 Q, maskedPrimitiveMass N m d/d.totient :=
  switched_lift_majorant N Q _ (fun j hj => ⟨(mem_filter.mp hj).2.1,hQ j hj⟩)

#print axioms switched_character_orthogonality
#print axioms maskedSwitchedSum_lift
#print axioms oddSwitchModuli_lift

end
end Erdos287PrimeTheory.Chen

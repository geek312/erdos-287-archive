import verification.Scheme13RootSum

/-! A label vector has a unique reduced root of the auxiliary modulus.
The root itself recovers every label, so grouping by residue incurs no
multiplicity factor. -/
namespace Erdos287.Scheme13LabelResidue
open Finset Erdos287GapTheory.AffineSieve LocalModel Scheme11Grouped
open Scheme13VectorWeight Scheme13RationalShift Scheme13MangoldtRows
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {ι : Type*} [Fintype ι] {A v u : ι → ℕ}
  {P X t n r : ℕ} {i j : ι}

def Hits (A v : ι → ℕ) (P n : ℕ) := P ∣ n ∧ ∀ a, v a ∣ form A a n

def point (A v : ι → ℕ) (P : ℕ) := if h : ∃ n, Hits A v P n then Nat.find h else 0

def residue (A v : ι → ℕ) (i : ι) (P : ℕ) := form A i (point A v P) % q v

def key (A : ι → ℕ) (i : ι) (P : ℕ) (v : ι → ℕ) := (q v,residue A v i P)

theorem own (s : System A P) (h : Label P i j v) : Hits A v P (point A v P) := by
  have c : ∀ a, (A a).Coprime (v a) :=
    fun a => (Scheme13RationalShift.unit s a (h.good.of_dvd_left (dvd_prod_of_mem v (mem_univ a)))).symm
  obtain ⟨z,hz⟩ := presieved_crt A v h.good.symm c h.separate
  have hp : 0 < (P * ∏ a, v a) := Nat.mul_pos s.pos (Nat.pos_of_ne_zero h.free.ne_zero)
  let : NeZero (P * ∏ a, v a) := ⟨hp.ne'⟩
  have u : ∃ n, Hits A v P n := ⟨z.val,(hz z.val).mpr (ZMod.natCast_zmod_val z)⟩
  rw [point,dif_pos u]
  exact Nat.find_spec u

omit [Fintype ι] in
theorem combine (c : compatible v) {n r : ℕ} (e : ∀ a, n ≡ r [MOD v a]) (S : Finset ι) :
    n ≡ r [MOD ∏ a ∈ S, v a] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert a S ha ih =>
    have cp : Nat.Coprime (v a) (∏ b ∈ S, v b) :=
      Nat.coprime_prod_right_iff.mpr (fun b hb => c (fun f => ha (f.symm ▸ hb)))
    rw [prod_insert ha,← Nat.modEq_and_modEq_iff_modEq_mul cp]
    exact ⟨e a,ih⟩

theorem label_law (s : System A P) (h : Label P i j v) (n : ℕ) :
    n ≡ residue A v i P [MOD q v] ↔ ∀ a, shifted (A i) (A a) (v a) n := by
  let z := point A v P
  have base (a : ι) : shifted (A i) (A a) (v a) (form A i z) :=
    (shift_iff (Scheme13RationalShift.unit s i
      (h.good.of_dvd_left (dvd_prod_of_mem v (mem_univ a))))).mpr ((own s h).2 a)
  have m : residue A v i P ≡ form A i z [MOD q v] := Nat.mod_modEq _ _
  constructor
  · intro hz a
    have h1 := ((hz.trans m).of_dvd (dvd_prod_of_mem v (mem_univ a)))
    exact ((h1.mul_left (A a)).add_right (A i)).trans (base a)
  · intro hn
    apply Nat.ModEq.trans _ m.symm
    refine combine h.separate ?_ univ
    intro a
    have cp : (v a).Coprime (A a) :=
      Scheme13RationalShift.unit s a (h.good.of_dvd_left (dvd_prod_of_mem v (mem_univ a)))
    exact Nat.ModEq.cancel_left_of_coprime cp
      (Nat.ModEq.add_right_cancel' (A i) ((hn a).trans (base a).symm))

theorem refines (s : System A P) (x : Label P i j v) (y : Label P i j u)
    (e : key A i P v = key A i P u) (a : ι) : v a ∣ u a := by
  obtain ⟨eq,er⟩ : q v = q u ∧ residue A v i P = residue A u i P := Prod.mk.inj e
  have m : form A i (point A v P) ≡ residue A v i P [MOD q v] :=
    (Nat.mod_modEq _ _).symm
  rw [eq,er] at m
  have w (b : ι) : u b ∣ form A b (point A v P) :=
    (shift_iff (Scheme13RationalShift.unit s i
      (y.good.of_dvd_left (dvd_prod_of_mem u (mem_univ b))))).mp ((label_law s y _).mp m b)
  have d : v a ∣ (∏ b ∈ univ.erase a,u b)*u a := by
    rw [prod_erase_mul _ _ (mem_univ a)]
    change v a ∣ q u
    rw [← eq]
    exact dvd_prod_of_mem v (mem_univ a)
  have cp : Nat.Coprime (v a) (∏ b ∈ univ.erase a, u b) := by
    refine Nat.coprime_prod_right_iff.mpr fun b hb => ?_
    have sh := own s x
    have z := separated s sh.1 (mem_erase.mp hb).1.symm
    exact (z.of_dvd_left (sh.2 a)).of_dvd_right (w b)
  exact cp.dvd_of_dvd_mul_left d

theorem unique_label (s : System A P) (x : Label P i j v) (y : Label P i j u)
    (e : key A i P v = key A i P u) : v = u :=
  funext fun a => Nat.dvd_antisymm (refines s x y e a) (refines s y x e.symm a)

def Root (A : ι → ℕ) (i j : ι) (P : ℕ) (w : ℕ × ℕ) : Prop :=
  Squarefree w.1 ∧ w.1.Coprime (A i * P) ∧ w.2 < w.1 ∧ w.2.Coprime w.1 ∧
  ∀ p ∈ w.1.primeFactors, ∃ a, a ≠ i ∧ a ≠ j ∧ shifted (A i) (A a) p w.2

theorem root (s : System A P) (h : Label P i j v) : Root A i j P (key A i P v) := by
  refine ⟨h.free,(Scheme13RationalShift.unit s i h.good).mul_right h.good,
    Nat.mod_lt _ (Nat.pos_of_ne_zero h.free.ne_zero),?_,?_⟩
  · have a := own s h
    have cp : (form A i (point A v P)).Coprime (q v) := by
      refine Nat.coprime_prod_right_iff.mpr fun x _ => ?_
      by_cases e : x = i
      · rw [e,h.erase₁]
        exact Nat.coprime_one_right _
      exact (separated s a.1 (Ne.symm e)).of_dvd_right (a.2 x)
    change Nat.Coprime (form A i (point A v P) % q v) (q v)
    rw [Nat.Coprime,← Nat.gcd_rec,Nat.gcd_comm]
    exact cp
  · intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨a,_,ha⟩ := (pr.prime.dvd_finsetProd_iff v).mp dv
    have law := (label_law s h (residue A v i P)).mp (Nat.ModEq.refl _) a
    refine ⟨a,?_,?_,Nat.ModEq.of_dvd ha law⟩
    · intro e
      rw [e,h.erase₁] at ha
      exact pr.not_dvd_one ha
    · intro e
      rw [e,h.erase₂] at ha
      exact pr.not_dvd_one ha


open ArithmeticFunction hiding log

def Delta (A : ι → ℕ) (i j : ι) (P X : ℕ) (w : ℕ × ℕ) (t : ℕ) : ℝ :=
  if t.Coprime (A i * P) ∧ t.Coprime w.1 then
    (∑ h ∈ Ioc 0 X, if h ≡ 1 [MOD A i * P] ∧ h ≡ w.2 [MOD w.1] ∧
      shifted (A i) (A j) t h then vonMangoldt h else 0) -
      (X:ℝ)/(((A i * P).totient:ℝ)*(w.1*t).totient)
  else 0

omit [Fintype ι] in
theorem phi (s : System A P) (i : ι) :
    (A i * P).totient = A i * P.totient := by
  apply phi_slope_presieve (s.slope i).ne' s.pos.ne'
  intro p hp
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨pr,s.fixed i p pr dv,s.pos.ne'⟩

omit [Fintype ι] in
theorem cop (s : System A P) (i : ι) (t : ℕ) :
    t.Coprime (A i * P) ↔ t.Coprime P :=
  ⟨fun h => h.of_dvd_right (dvd_mul_left _ _),
    fun h => (Scheme13RationalShift.unit s i h).mul_right h⟩

theorem identity (s : System A P) (h : Label P i j v) (X t : ℕ) :
    change A v i j P t X = Delta A i j P X (key A i P v) t := by
  simp only [change,Delta,key,cop s i t]
  split_ifs with ok
  · rw [phi s i,Nat.totient_mul ok.2.symm,Nat.cast_mul,Nat.cast_mul]
    congr 1
    unfold psi
    refine sum_congr rfl fun a _ => ?_
    simp only [incidenceClass,label_law s h a]
    have same (p : Prop) (d d' : Decidable p) (x y : ℝ) :
        @ite ℝ p d x y = @ite ℝ p d' x y := by rw [Subsingleton.elim d d']
    exact same _ _ _ _ _
  · rfl


end
end Erdos287.Scheme13LabelResidue

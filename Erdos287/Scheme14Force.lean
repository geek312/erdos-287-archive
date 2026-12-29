import Erdos287.Scheme14TrialSupply

namespace Erdos287.Scheme14
open Filter Finset Real Scheme5 Scheme6 Scheme9Isolation Scheme13Supply
open Scheme13Spacing Scheme13Sampling Scheme13UnconditionalClosure Scheme13Omission
open Erdos287GapTheory
noncomputable section
set_option maxHeartbeats 1800000

def Pair (D Y b z : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z = b*p ∧ z+1 = (b+1)*q ∧
    Y < D*p ∧ Y < D*q ∧ B (Y/p) < p ∧ B (Y/q) < q

variable {G d m D b Y z : ℕ}

theorem Pair.avoid (h : Pair D Y b z) {X : ℕ} (hX : X ≤ Y)
    {S : Finset ℕ} (hs : ∀ n ∈ S, 0 < n ∧ n ≤ X) (hu : mass S = 1) : z ∉ S ∧ z+1 ∉ S := by
  have hS (n) (hn : n ∈ S) := And.intro (hs n hn).1 ((hs n hn).2.trans hX)
  obtain ⟨p,q,hp,hq,hz,hw,_,_,vp,vq⟩ := h
  constructor
  · intro hmem
    have t := (survives hp hS vp).mpr ⟨z,hmem,hz.symm ▸ dvd_mul_left _ _⟩
    exact hp.not_dvd_one (by simpa [hu] using t)
  · intro hmem
    have t := (survives hq hS vq).mpr ⟨z+1,hmem,by rw [hw];exact dvd_mul_left _ _⟩
    exact hq.not_dvd_one (by simpa [hu] using t)

theorem apart_many {Z : Finset ℕ} (hb : 0 < b) (h : ∀ z ∈ Z, Pair D Y b z) :
    Separated Z := by
  intro z hz he
  have dv {j : ℕ} (u : j ∈ Z) : b+1 ∣ j+1 := by
    obtain ⟨_,q,_,_,_,e,_⟩ := h j u
    exact ⟨q,e⟩
  have r : b+1 ∣ 1 := by simpa using Nat.dvd_sub (dv he) (dv hz)
  exact (by omega : b+1 ≠ 1) (Nat.eq_one_of_dvd_one r)

theorem force_many (mp : 0 < m) (supply : Abundant G d m) (p : Plan G d) :
    ∃ (D : ℕ) (c : ℝ), 0 < D ∧ 0 < c ∧ ∀ᶠ Y : ℕ in atTop,
      ∃ g h, edge d g h ∧ ∃ b : ℕ, 0 < b ∧ b < D ∧ ∃ Z : Finset ℕ,
      Size (G*m) c Y Z.card ∧ ∀ z ∈ Z, p.lower g h * Y < z ∧
        (z:ℝ) < p.upper g h * Y ∧ Pair D Y b z := by
  obtain ⟨B,hB,mono,fit⟩ := choose_scale p
  let L := (∑ g, row p.c B g)+1
  let φ : Fin G → Fin L := fun g => ⟨row p.c B g,Nat.lt_succ_of_le
    (single_le_sum (f:=row p.c B) (fun _ _ => Nat.zero_le _) (mem_univ g))⟩
  have inc : StrictMono φ := fun _ _ h => mono h
  obtain ⟨F,t,o⟩ := exists_tight_constellation L 1 m mp
  obtain ⟨c,hc,S⟩ := supply (fun z => F.slope (φ z.1) z.2) (fun _ => positive F _ _)
    (grid_injective F o inc.injective) (short B hB)
  have grow := start_grows F.scale_pos hB
  have good : ∀ᶠ Y : ℕ in atTop, ∀ g h, edge d g h →
      p.lower g h*(((φ h).val:ℝ)-(φ g).val+1)*Y+F.U < (B:ℝ)*Y ∧
      ((B:ℝ)+1)*Y+F.D < p.upper g h*(((φ h).val:ℝ)-(φ g).val-1)*Y := by
    refine eventually_all.mpr fun g => eventually_all.mpr fun h => ?_
    by_cases gh : edge d g h
    · exact (margins F.U F.D (fit g h gh).1 (fit g h gh).2).mono (fun _ hh _ => hh)
    · exact Eventually.of_forall fun _ e => False.elim (gh e)

  let D := F.U + F.D + 1
  have du : F.U < D := by unfold D; omega
  have up := F.scale_pos
  refine ⟨D,c / (F.U * (2:ℝ)^(17*(G*m))),by omega,by positivity,?_⟩
  filter_upwards [grow.eventually S,grow.eventually (eventually_gt_atTop
    (Erdos287GapTheory.B F.U)),eventually_ge_atTop F.U,good,eventually_ge_atTop B]
    with Y hs hb hy hh hby
  obtain ⟨g,h,gh,ed,i,j,T,sub,sz,freq⟩ := hs
  have he : edge d g h := by
    unfold ValidDiff at ed
    rw [Nat.dist_eq_sub_of_le gh.le] at ed
    exact ⟨gh,ed⟩
  have hgh : (φ g).val < (φ h).val := inc (show g < h from gh)
  let q := F.site (φ h) j - F.site (φ g) i
  have lt := o.2.1 _ _ hgh i j
  have qp : 0 < q := Nat.sub_pos_of_lt lt
  obtain ⟨k,hk⟩ := o.2.2 (φ g) (φ h) i j lt
  change F.site (φ g) i = q*k at hk
  have hk' : F.site (φ h) j = q*(k+1) := by
    rw [Nat.mul_succ,← hk];unfold q;omega
  have sk := F.site_bound (φ g) i
  have kp : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ sk.1 : 0 < q*k)
  have ku : k ≤ F.D := (Nat.le_mul_of_pos_left k qp).trans (hk ▸ sk.2)
  let z (n : ℕ) := k*(F.slope (φ g) i*n+1)
  have inj : Function.Injective z := fun _ _ e => Nat.eq_of_mul_eq_mul_left
    (positive F (φ g) i) (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left kp e))
  refine ⟨g,h,he,k,kp,by unfold D;omega,T.image z,?_,?_⟩
  · rw [card_image_of_injective _ inj]
    apply sz.move hc (by omega) (by omega) up
    · have hu := Nat.lt_mul_div_succ (B*Y) up
      rw [Nat.mul_succ] at hu
      have := Nat.mul_le_mul_right Y hB
      unfold startAt;omega
    · unfold startAt
      rw [pow_two]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_right _ hby)
  intro w hw
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hw
  obtain ⟨hY,nl,nu⟩ := sampling up hB hy (sub hn)
  obtain ⟨pg,ph⟩ := freq n hn
  have big (a : ℕ) (pa : 0 < a) : Y < D*(a*n+1) ∧ Erdos287GapTheory.B (Y/(a*n+1)) < a*n+1 := by
    have bigN := Nat.le_mul_of_pos_left n pa
    have ny : Y < F.U*(a*n+1) := hY.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) up)
    have bn := hb.trans_le (mem_Icc.mp (sub hn)).1
    exact ⟨ny.trans_le (Nat.mul_le_mul_right _ du.le),
      (B_mono ((Nat.div_lt_iff_lt_mul (by omega)).mpr ny).le).trans_lt (by omega)⟩
  have eq : q*z n = F.U*n*F.Δ + F.site (φ g) i := by
    unfold z
    rw [← mul_assoc,← hk,mul_add,← mul_assoc,slope_identity]
    ring
  have eq' : (k+1)*(F.slope (φ h) j*n+1) = z n+1 := by
    apply Nat.eq_of_mul_eq_mul_left qp
    rw [← mul_assoc,← hk',mul_add,← mul_assoc,slope_identity,Nat.mul_one,
      Nat.mul_succ q (z n),eq]
    have step : F.site (φ g) i+q=F.site (φ h) j := by unfold q;omega
    rw [← step]
    ring
  obtain ⟨a,b',_⟩ := p.fits g h he
  obtain ⟨sl,su⟩ := spacings F t hgh i j
  obtain ⟨ml,mu⟩ := hh g h he
  have pos := locate a b' qp F.step_pos sk.2 sl su ml mu nl nu eq
  have left := big _ (positive F (φ g) i)
  have right := big _ (positive F (φ h) j)
  exact ⟨pos.1,pos.2,_,_,pg,ph,rfl,eq'.symm,left.1,right.1,left.2,right.2⟩

end
end Erdos287.Scheme14

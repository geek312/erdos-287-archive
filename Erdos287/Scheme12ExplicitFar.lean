import Erdos287.Scheme9GRHIsolatedScales

/-! Five sparse layouts. The grouped prime moment supply is a hypothesis.
The height comparison only manipulates exponents symbolically. -/
namespace Erdos287.Scheme12ExplicitFar
open Finset Scheme5

def tower (h : ℕ) := 2^(2^h)

theorem height_step {u e s : ℕ} (hu : 8 ≤ u) (he : e ≤ u)
    (hs : s ≤ u*(2^e+1)+2^(7*u)) : s ≤ 2^(u*u) := by
  have small : 2^e+1 ≤ 2^(u+1) := by
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^e := by positivity
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) he
    omega
  have first : u*(2^e+1) ≤ 2^(7*u) := by
    refine (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=u)).le small).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have largest : 7*u+1 ≤ u*u := by
    have := Nat.mul_le_mul_right u hu
    omega
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) largest)
  rw [pow_succ]
  omega

theorem height_general {h t s : ℕ} (hh : 16 ≤ h) (ht : t ≤ 40000)
    (hs : s ≤ tower h*(tower t+1)+2^(7*tower h)) : s ≤ 2^(tower (h+1)) := by
  have hl : 40000 ≤ (2:ℕ)^h :=
    (show 40000 ≤ (2:ℕ)^16 by decide).trans (Nat.pow_le_pow_right (by decide) hh)
  have hu : 8 ≤ tower h :=
    (show 8 ≤ (2:ℕ)^3 by decide).trans (Nat.pow_le_pow_right (by decide) (le_trans (by decide) hl))
  have he : 2^t ≤ tower h := Nat.pow_le_pow_right (by decide) (ht.trans hl)
  have eq : tower (h+1) = tower h*tower h := by
    unfold tower
    rw [pow_succ, mul_two, pow_add]
  rw [eq]
  exact height_step hu he hs

theorem height {s : ℕ} (hs : s ≤ tower 5262*(tower 40000+1)+2^(7*tower 5262)) :
    s ≤ 2^(tower 5263) :=
  Eq.mp (congrArg (fun n : ℕ => s ≤ 2^(tower n)) (show 5262+1 = 5263 by decide))
    (height_general (h:=5262) (t:=40000) (by decide) le_rfl hs)

def selected (d : ℕ) : Prop := d=2 ∨ d=3 ∨ d=7 ∨ d=22 ∨ d=77

theorem cover {X Y : ℕ} (lo : 2*X ≤ Y) (hi : Y ≤ 100*X) :
    ∃ d, selected d ∧ 369*((d+3)*X) ≤ 1000*Y ∧ 74*Y ≤ 100*(d*X) := by
  unfold selected
  by_cases h₂ : 74*Y ≤ 100*(2*X)
  · exact ⟨2,by omega,by omega,h₂⟩
  by_cases h₃ : 74*Y ≤ 100*(3*X)
  · exact ⟨3,by omega,by omega,h₃⟩
  by_cases h₇ : 74*Y ≤ 100*(7*X)
  · exact ⟨7,by omega,by omega,h₇⟩
  by_cases h₂₂ : 74*Y ≤ 100*(22*X)
  · exact ⟨22,by omega,by omega,h₂₂⟩
  exact ⟨77,by omega,by omega,by omega⟩

def pos (d : ℕ) (i : Fin 5) := 2*(if i.val ≤ 2 then i.val else d+i.val-1)

variable {d m : ℕ}

theorem distances (hd : 2 ≤ d) {g h : Fin 5} (gh : g.val < h.val) :
    let x := pos d h - pos d g
    (2 ≤ x ∧ x ≤ 4) ∨ (2*d ≤ x ∧ x ≤ 2*(d+3)) := by
  dsimp [pos]
  split_ifs <;> omega

structure Layout (d m : ℕ) where
  site : Fin 5 → Fin m → ℕ
  Δ : ℕ
  U : ℕ
  D : ℕ
  step_pos : 0 < Δ
  scale_pos : 0 < U
  site_bound : ∀ g i, 0 < site g i ∧ site g i ≤ D
  site_dvd : ∀ g i, site g i ∣ U * Δ
  spacing : ∀ g h : Fin 5, g.val < h.val → ∀ i j : Fin m,
    let q := site h j - site g i
    q ∣ site g i ∧ 9999 * ((pos d h - pos d g) * Δ) ≤ 10000 * q ∧
      10000 * q ≤ 10001 * ((pos d h - pos d g) * Δ)

def Layout.slope (F : Layout d m) (g : Fin 5) (i : Fin m) := F.U * F.Δ / F.site g i

def counts (F : Layout d m) (n : ℕ) (g : Fin 5) :=
  (univ.filter fun i => (F.slope g i * n + 1).Prime).card

def Supply (F : Layout d m) (N₀ : ℕ) : Prop :=
  ∀ N ≥ N₀, ∃ w : ℕ → ℝ, (∀ n ∈ sampleWindow N, 0 ≤ w n) ∧
    ControlledMoments 12 (9/2) (sampleWindow N) w (counts F)

def start (F : Layout d m) (N₀ : ℕ) :=
  10000*(F.D + F.U + 1) + F.U * (N₀ + BThreshold F.U + 1)

private theorem grid_pair (hd : 2 ≤ d) (F : Layout d m) {g h : Fin 5} (gh : g.val < h.val)
    (i j : Fin m) :
    let x := pos d h - pos d g
    ∃ k s : ℕ, k ≤ F.D ∧ k * F.slope g i = s ∧ (k+1) * F.slope h j = s ∧
      9999 * (x*s) ≤ 10000 * F.U ∧ 10000 * F.U ≤ 10001 * (x*s) := by
  have px : 0 < pos d h - pos d g := by have := distances hd gh; dsimp only at this; omega
  let q := F.site h j - F.site g i
  obtain ⟨dv,hlo,hhi⟩ := F.spacing g h gh i j
  have qp : 0 < q := by
    have := Nat.mul_pos px F.step_pos
    dsimp [q]; omega
  obtain ⟨k,hk⟩ := dv
  change F.site g i = q * k at hk
  have hk' : F.site h j = q * (k+1) := by
    rw [Nat.mul_succ, ← hk]; dsimp [q] at qp ⊢; omega
  have size : k ≤ F.D := by
    have hh := Nat.mul_le_mul_right k qp
    have := (F.site_bound g i).2
    omega
  let s := k * F.slope g i
  have hs : q * s = F.U * F.Δ := by
    dsimp only [s]; rw [← Nat.mul_assoc, ← hk]
    exact Nat.mul_div_cancel' (F.site_dvd g i)
  have hs' : (k+1) * F.slope h j = s := by
    apply Nat.eq_of_mul_eq_mul_left qp
    rw [hs, ← Nat.mul_assoc, ← hk']
    exact Nat.mul_div_cancel' (F.site_dvd h j)
  refine ⟨k,s,size,rfl,hs',?_⟩
  let x := pos d h - pos d g
  change 9999 * (x * F.Δ) ≤ 10000*q at hlo
  change 10000*q ≤ 10001 * (x * F.Δ) at hhi
  have a := Nat.mul_le_mul_right s hlo
  have b := Nat.mul_le_mul_right s hhi
  rw [Nat.mul_assoc 10000, hs, Nat.mul_assoc 9999, Nat.mul_assoc x,
    Nat.mul_comm F.Δ, ← Nat.mul_assoc x, ← Nat.mul_assoc 9999 (x*s), ← Nat.mul_assoc 10000 F.U] at a
  rw [Nat.mul_assoc 10000, hs, Nat.mul_assoc 10001, Nat.mul_assoc x,
    Nat.mul_comm F.Δ, ← Nat.mul_assoc x, ← Nat.mul_assoc 10001 (x*s), ← Nat.mul_assoc 10000 F.U] at b
  exact ⟨Nat.le_of_mul_le_mul_right a F.step_pos,Nat.le_of_mul_le_mul_right b F.step_pos⟩

def sample (F : Layout d m) (Y t : ℕ) := (999 * (t*Y)) / (1000 * F.U)

private theorem sample_bounds (F : Layout d m) {N₀ X Y t : ℕ}
    (big : start F N₀ ≤ X) (xy : X ≤ Y) (ht : 2 ≤ t) :
    N₀ ≤ sample F Y t ∧ BThreshold F.U < sample F Y t ∧
    ∀ n ∈ sampleWindow (sample F Y t), Y < F.U*n ∧
      999*(t*Y) ≤ 1000*(F.U*n) + 1000*F.U ∧ 10000*(F.U*n) ≤ 9992*(t*Y) := by
  have hu := F.scale_pos
  have yy := Nat.mul_le_mul_right Y ht
  unfold start at big
  let N := sample F Y t
  have low : 999*(t*Y) < 1000*(F.U*N) + 1000*F.U := by
    have a := Nat.lt_mul_div_succ (999*(t*Y)) (show 0<1000*F.U by positivity)
    dsimp [N,sample]
    rw [Nat.mul_succ, Nat.mul_assoc] at a
    exact a
  have high : 1000*(F.U*N) ≤ 999*(t*Y) := by
    dsimp [N,sample];rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have big' : F.U*(N₀ + BThreshold F.U + 1) ≤ F.U*N := by omega
  have large := Nat.le_of_mul_le_mul_left big' hu
  change N₀ ≤ N ∧ BThreshold F.U < N ∧ ∀ n ∈ sampleWindow N, _
  refine ⟨by omega, by omega, ?_⟩
  intro n hn
  obtain ⟨nl,nr⟩ := mem_Icc.mp hn
  have hn' : 10000*n ≤ 10001*N := by omega
  have nl' := Nat.mul_le_mul_left F.U nl
  have nr' := Nat.mul_le_mul_left F.U hn'
  rw [Nat.mul_left_comm, Nat.mul_left_comm F.U 10001] at nr'
  omega

/-- A successful trial at scale Y. Each edge yields an omitted pair at z,z+1
for every exceptional denominator set of maximum at most Y. -/
private theorem omitted_pair (hd : 2 ≤ d) (F : Layout d m) {N₀ X Y V : ℕ}
    (big : start F N₀ ≤ X) (xv : X ≤ V) (yv : 74*Y ≤ 100*V)
    {n : ℕ} (hn : n ∈ sampleWindow (sample F V 2))
    {g h : Fin 5} (gh : g.val < h.val)
    (pg : 0 < counts F n g) (ph : 0 < counts F n h) :
    let x := pos d h-pos d g
    ∃ z : ℕ, 998*(2*V) ≤ 1000*(x*z) ∧
      (∀ M ≥ X, 2*V ≤ x*M → z < M) ∧
      ∀ (A : Finset ℕ) (ha : IsExceptionalSet A), A.max' ha.nonempty ≤ Y →
         z ∉ A ∧ z+1 ∉ A := by
  obtain ⟨i,hi⟩ := card_pos.mp pg
  obtain ⟨j,hj⟩ := card_pos.mp ph
  obtain ⟨_,small,box⟩ := sample_bounds F big xv (t:=2) (by decide)
  obtain ⟨size,low,high⟩ := box n hn
  let x := pos d h-pos d g
  obtain ⟨k,s,hk,hka,hkb,l,u⟩ := grid_pair hd F gh i j
  change 9999 * (x*s) ≤ 10000 * F.U at l
  change 10000 * F.U ≤ 10001 * (x*s) at u
  have l' := Nat.mul_le_mul_right n l
  have u' := Nat.mul_le_mul_right n u
  rw [Nat.mul_assoc,Nat.mul_assoc x,Nat.mul_assoc 10000] at l'
  rw [Nat.mul_assoc,Nat.mul_assoc 10001,Nat.mul_assoc x] at u'
  have large : 10000*(F.D+F.U+1) ≤ X := by unfold start at big;omega
  have vsize : Y < F.U*n := by omega
  refine ⟨s*n+k,?_,?_,?_⟩
  · have ge := Nat.mul_le_mul_left x (Nat.le_add_right (s*n) k)
    change _ ≤ 1000*(x*(s*n+k))
    omega
  · intro M hM mx
    change 2*V ≤ x*M at mx
    have v := Nat.mul_le_mul_left x (show 10000*k ≤ M by omega)
    rw [Nat.mul_left_comm] at v
    apply Nat.lt_of_mul_lt_mul_left (a:=x)
    rw [Nat.mul_add]
    omega
  · intro A hA ma
    have avoid (g : Fin 5) (i : Fin m) (p : Nat.Prime (F.slope g i * n + 1)) :=
      show ∀ a ∈ A, ¬ (F.slope g i*n+1 ∣ a) from by
        have sp : 0 < F.slope g i := Nat.div_pos (Nat.le_of_dvd
          (Nat.mul_pos F.scale_pos F.step_pos)
          (F.site_dvd g i)) (F.site_bound g i).1
        have le : n ≤ F.slope g i * n := by simpa using Nat.mul_le_mul_right n sp
        have bound := Nat.mul_le_mul_left F.U le
        have nl := (mem_Icc.mp hn).1
        apply prime_multiple_excluded hA p (C:=F.U) F.scale_pos _ (by omega)
        rw [Nat.add_mul, Nat.mul_add F.U]
        omega
    constructor
    · intro ha
      apply avoid _ _ (mem_filter.mp hi).2 _ ha
      exact ⟨k,by rw [← hka]; ring⟩
    · intro ha
      apply avoid _ _ (mem_filter.mp hj).2 _ ha
      exact ⟨k+1,by rw [← hkb]; ring⟩


set_option maxHeartbeats 1000000 in
theorem exclude_layout (F : Layout d m) {N₀ X Y : ℕ} (input : Supply F N₀)
    (big : start F N₀ ≤ X) (lo : 2*X ≤ Y) (hd : 2 ≤ d)
    (l : 369*((d+3)*X) ≤ 1000*Y) (u : 74*Y ≤ 100*(d*X))
    (ex : ExceptionalMax X) (ey : ExceptionalMax Y) : False := by
  let V := min Y (d*X)
  have dx := Nat.mul_le_mul_right X hd
  have xv : X ≤ V := by dsimp [V]; omega
  have yv : 74*Y ≤ 100*V := by dsimp [V]; omega
  have dv : 369*((d+3)*X) ≤ 1000*V := by
    dsimp [V]; rw [Nat.add_mul] at l ⊢; omega
  obtain ⟨w,hw,hc⟩ := input _ (sample_bounds F big xv (t:=2) (by decide)).1
  have test := moment_surplus_of_controlled (d:=1) (by decide) (by norm_num) (by norm_num) hc
  obtain ⟨n,hn,i,k,ik,_,hp,hq⟩ := pair_of_moment_surplus (by decide) (by decide) hw test
  obtain ⟨z,low,up,miss⟩ := omitted_pair hd F big xv yv hn ik hp hq
  let x := pos d k - pos d i
  change 998*(2*V) ≤ 1000*(x*z) at low
  rcases distances hd ik with inner | cross
  · have high := up Y (by omega)
      ((Nat.mul_le_mul_left 2 (min_le_left Y (d*X))).trans (Nat.mul_le_mul_right Y inner.1))
    have limit : x*z ≤ 4*z := Nat.mul_le_mul_right z inner.2
    obtain ⟨A,hA,rfl⟩ := ey
    have both := miss A hA le_rfl
    have := min_bound_36790 hA
    exact (hA.gap_le_two z (by omega) high).elim both.1 both.2
  · change 2*d ≤ x ∧ x ≤ 2*(d+3) at cross
    have top : 2*V ≤ (2*d)*X := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (min_le_right _ _)
    have high := up X le_rfl (top.trans (Nat.mul_le_mul_right X cross.1))
    have xmax : x*X ≤ 2*((d+3)*X) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right X cross.2
    have zl : 36790*X ≤ 100000*z := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < x by omega)
      rw [Nat.mul_left_comm, Nat.mul_left_comm x 100000]
      omega
    obtain ⟨A,hA,rfl⟩ := ex
    have both := miss A hA (by omega)
    have := min_bound_36790 hA
    exact (hA.gap_le_two z (by omega) high).elim both.1 both.2
private theorem lcmUpTo_eq (C : ℕ) : lcmUpTo C = Nat.lcmUpto C := by
  induction C with
  | zero => simp [lcmUpTo, Nat.lcmUpto]
  | succ C ih =>
    have hs : Finset.Icc 1 (C+1) = insert (C+1) (Finset.Icc 1 C) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    change (List.range (C+1)).foldl _ 1 = _
    rw [List.range_succ, List.foldl_append]
    change Nat.lcm (lcmUpTo C) (C+1) = _
    rw [ih]
    change Nat.lcm (Nat.lcmUpto C) (C+1) = (Finset.Icc 1 (C+1)).lcm id
    rw [hs, Finset.lcm_insert]
    exact Nat.lcm_comm _ _

open Real in
theorem threshold_le {U : ℕ} (hU : 1 ≤ U) : BThreshold U ≤ U*2^(5*U) := by
  have hu : 1 ≤ (U:ℝ) := by exact_mod_cast hU
  have hl := Chebyshev.psi_le hu
  rw [Chebyshev.psi_eq_log_lcmUpto] at hl
  have hs : 0 < √(U:ℝ) := by positivity
  have ln : log (U:ℝ) ≤ √(U:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < √(U:ℝ)/2 by positivity)
    rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt (by positivity)] at h
    linarith [Real.log_two_lt_d9]
  have bl : (Nat.lcmUpto U:ℝ) ≤ ↑((2:ℕ)^(5*U)) := by
    apply (Real.log_le_log_iff (by exact_mod_cast Nat.lcmUpto_pos U) (by positivity)).mp
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at hl
    push_cast at hl ⊢
    nlinarith [mul_le_mul_of_nonneg_left ln hs.le,Real.sq_sqrt (show 0 ≤ (U:ℝ) by positivity),
      mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (show 0 ≤ (U:ℝ) by positivity)]
  have nat : Nat.lcmUpto U ≤ 2^(5*U) := by exact_mod_cast bl
  unfold BThreshold
  rw [lcmUpTo_eq]
  have h := sum_le_sum (s:=Icc 1 U) (fun j _ => (Nat.div_le_self (Nat.lcmUpto U) j).trans nat)
  simpa [Nat.card_Icc] using h


theorem start_le (F : Layout d m) {W N₀ : ℕ} (hD : F.D ≤ F.U)
    (hu : 4 ≤ F.U) (hw : F.U ≤ W) :
    start F N₀ ≤ W*(N₀+1) + 2^(7*W) := by
  let U := F.U
  have pos : 4 ≤ U := hu
  have pu : U ≤ 2^U := (Nat.lt_two_pow_self (n:=U)).le
  have pu' : U ≤ 2^(U-1) := by have := Nat.lt_two_pow_self (n:=U-1); omega
  have first : 10000*(F.D+F.U+1) ≤ 2^(7*U-1) := by
    have h : 10000*(F.D+F.U+1) ≤ 30000*U := by dsimp [U]; omega
    refine (h.trans (Nat.mul_le_mul (show 30000 ≤ (2:ℕ)^15 by decide) pu)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have second : U*BThreshold U ≤ 2^(7*U-1) := by
    refine (Nat.mul_le_mul pu (threshold_le (show 1 ≤ U by omega))).trans ?_
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pu')).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have combine : 10000*(F.D+F.U+1)+U*BThreshold U ≤ 2^(7*U) := by
    refine (Nat.add_le_add first second).trans_eq ?_
    rw [← mul_two,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 7*U)]
  calc
    _ = U*(N₀+1)+(10000*(F.D+F.U+1)+U*BThreshold U) := by unfold start U; ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ hw)
      (combine.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hw)))

theorem isolate {S N₀ X Y : ℕ}
    (input : ∀ d, selected d → ∃ (m : ℕ) (F : Layout d m), start F N₀ ≤ S ∧ Supply F N₀)
    (big : S ≤ X) (lo : 2*X ≤ Y) (hi : Y ≤ 100*X)
    (ex : ExceptionalMax X) (ey : ExceptionalMax Y) : False := by
  obtain ⟨d,sel,l,u⟩ := cover lo hi
  obtain ⟨m,F,hs,hf⟩ := input d sel
  have hd : 2 ≤ d := by unfold selected at sel; omega
  exact exclude_layout F hf (hs.trans big) lo hd l u ex ey

/-- A common sparse grid may supply the five restrictions. Separate layouts
also work. Each still needs its own prime moments at the indicated onset. -/
theorem explicit_isolation {X Y : ℕ}
    (input : ∀ d, selected d → ∃ (m : ℕ) (F : Layout d m),
      F.D ≤ F.U ∧ 4 ≤ F.U ∧ F.U ≤ tower 5262 ∧ Supply F (tower 40000))
    (big : 2^(tower 5263) ≤ X) (lo : 2*X ≤ Y) (hi : Y ≤ 100*X)
    (ex : ExceptionalMax X) (ey : ExceptionalMax Y) : False := by
  refine isolate (N₀:=tower 40000) ?_ big lo hi ex ey
  intro d sel
  obtain ⟨m,F,hD,hu,hw,s⟩ := input d sel
  exact ⟨m,F,height (start_le F hD hu hw),s⟩

end Erdos287.Scheme12ExplicitFar

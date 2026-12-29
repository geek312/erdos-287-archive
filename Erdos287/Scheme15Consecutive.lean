import Erdos287.Scheme15SingleSiteCofactor
import Erdos287.Scheme15TrialDefs
import Erdos287.Scheme14NearQuantity

/-! Keep one affine edge for all retained trial parameters.
The product controls the sampling scale and a single site controls
the cost of eliminating both endpoint primes. -/
namespace Erdos287.Scheme15
open Finset Real Scheme5 Scheme12ExplicitFar Scheme14
noncomputable section
set_option maxHeartbeats 1600000

variable {N₀ U M n x Δ r t D K : ℕ}

def factor (K : ℕ) : ℝ := Scheme15Trial.c / ((tower 240000 : ℝ)*2^(17*K))

theorem tower_pos (h : ℕ) : 0 < tower h := pow_pos (by decide : 0 < (2:ℕ)) _

theorem factor_pos (K : ℕ) : 0 < factor K :=
  div_pos Scheme15Trial.c_pos (mul_pos (Nat.cast_pos.mpr (tower_pos 240000))
    (pow_pos (by norm_num) _))

def Many (K : ℕ) (a : ℝ) (M : ℕ) : Prop :=
  ∃ D b : ℕ, 0 < b ∧ ∃ Z : Finset ℕ, Size K (factor K) M Z.card ∧
    ∀ z ∈ Z, a*M ≤ z ∧ z < M ∧ Pair D M b z

theorem Many.locked {a : ℝ} (q : Many K a M) (mp : 0 < M) : Locked a M := by
  obtain ⟨D,b,_,Z,sz,h⟩ := q
  have p : 0 < Z.card := by
    by_contra! no
    unfold Size at sz
    rw [show Z.card = 0 by omega,Nat.cast_zero,zero_mul] at sz
    exact (mul_pos (factor_pos _) (Nat.cast_pos.mpr mp)).not_ge sz
  obtain ⟨z,hz⟩ := card_pos.mp p
  obtain ⟨lo,hi,w⟩ := h z hz
  refine ⟨z,lo,hi,fun A ha le => w.avoid le ?_ ?_⟩
  · intro n hn
    exact ⟨lt_of_lt_of_le (by decide) (ha.two_le _ hn),le_max' _ _ hn⟩
  · simpa [mass,one_div] using ha.sum_inv_eq_one

def Raw (D M k z : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z = k*p ∧ z+1 = (k+1)*q ∧
    M < D*p ∧ M < D*q

def Candidates (K D : ℕ) (a : ℝ) (M : ℕ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∃ Z : Finset ℕ, Size K (factor K) M Z.card ∧
    ∀ z ∈ Z, a*M ≤ z ∧ z < M ∧ Raw D M b z

theorem Candidates.eliminate {a : ℝ} (w : Candidates K D a M)
    (bd : D*BThreshold D ≤ M) : Many K a M := by
  obtain ⟨b,bp,Z,sz,f⟩ := w
  refine ⟨D,b,bp,Z,sz,?_⟩
  intro z hz
  obtain ⟨lo,hi,p,q,pp,qp,ep,eq,l,r⟩ := f z hz
  exact ⟨lo,hi,p,q,pp,qp,ep,eq,l,r,site_threshold pp.pos l bd,site_threshold qp.pos r bd⟩

theorem trial_bounds_site {R : ℕ} (pu : 0 < U) (hm : 1000000*U ≤ M)
    (hn : U*(N₀+R+1) ≤ M) :
    N₀ ≤ trialStart U M ∧ R < trialStart U M ∧
    ∀ n ∈ sampleWindow (trialStart U M), M < U*n ∧
      3999*(2*M) ≤ 4000*(U*n) + 4000*U ∧ 40000000*(U*n) ≤ 39993999*(2*M) := by
  let N := trialStart U M
  have low : 3999*(2*M) < 4000*(U*N) + 4000*U := by
    have a := Nat.lt_mul_div_succ (3999*(2*M)) (show 0<4000*U by positivity)
    dsimp [N,trialStart]
    rw [Nat.mul_succ, Nat.mul_assoc] at a
    exact a
  have high : 4000*(U*N) ≤ 3999*(2*M) := by
    dsimp [N,trialStart];rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have big : U*(N₀+R+1) ≤ U*N := by omega
  have large := Nat.le_of_mul_le_mul_left big pu
  change N₀ ≤ N ∧ R < N ∧ ∀ n ∈ sampleWindow N, _
  refine ⟨by omega,by omega,?_⟩
  intro n h
  obtain ⟨nl,nr⟩ := mem_Icc.mp h
  have hi : 10000*n ≤ 10001*N := by omega
  have lo := Nat.mul_le_mul_left U nl
  have up := Nat.mul_le_mul_left U hi
  rw [Nat.mul_left_comm, Nat.mul_left_comm U 10001] at up
  omega

theorem raw_edge {R : ℕ} (pu : 0 < U) (dp : 0 < Δ) (hm : 1000000*U ≤ M)
    (hn : U*(N₀+R+1) ≤ M)
    (lb : 2 ≤ x) (ub : x ≤ 8) (rp : 0 < r) (_tp : 0 < t) (ru : r ≤ U)
    (rd : r ≤ D) (td : t ≤ D) (dr : r ∣ U*Δ) (dt : t ∣ U*Δ)
    (sp : (t-r) ∣ r ∧ 9999*(x*Δ) ≤ 10000*(t-r) ∧ 10000*(t-r) ≤ 10001*(x*Δ)) :
    ∃ k : ℕ, 0 < k ∧ ∃ s : ℕ, 0 < s ∧ ∀ {n : ℕ}, n ∈ sampleWindow (trialStart U M) →
    Nat.Prime (U*Δ/r*n+1) → Nat.Prime (U*Δ/t*n+1) →
    9996*(2*M) ≤ 10000*(x*(s*n+k)) ∧ s*n+k < M ∧ Raw D M k (s*n+k) := by
  let q := t-r
  obtain ⟨dv,hlo,hhi⟩ := sp
  have qp : 0 < q := by
    have := Nat.mul_pos (show 0 < x by omega) dp
    unfold q;omega
  obtain ⟨k,hk⟩ := dv
  change r = q*k at hk
  have hk' : t = q*(k+1) := by
    rw [Nat.mul_succ,← hk];dsimp [q] at qp ⊢;omega
  have ku : k ≤ U := (Nat.le_mul_of_pos_left k qp).trans (hk ▸ ru)
  let s := k*(U*Δ/r)
  have hs : q*s = U*Δ := by
    dsimp only [s]; rw [← Nat.mul_assoc,← hk];exact Nat.mul_div_cancel' dr
  have hs' : (k+1)*(U*Δ/t) = s := by
    apply Nat.eq_of_mul_eq_mul_left qp
    rw [hs,← Nat.mul_assoc,← hk'];exact Nat.mul_div_cancel' dt
  change 9999 * (x * Δ) ≤ 10000*q at hlo
  change 10000*q ≤ 10001 * (x * Δ) at hhi
  have a := Nat.mul_le_mul_right s hlo
  have b := Nat.mul_le_mul_right s hhi
  rw [Nat.mul_assoc 10000, hs, Nat.mul_assoc 9999, Nat.mul_assoc x,
    Nat.mul_comm Δ, ← Nat.mul_assoc x, ← Nat.mul_assoc 9999 (x*s), ← Nat.mul_assoc 10000 U] at a
  rw [Nat.mul_assoc 10000, hs, Nat.mul_assoc 10001, Nat.mul_assoc x,
    Nat.mul_comm Δ, ← Nat.mul_assoc x, ← Nat.mul_assoc 10001 (x*s), ← Nat.mul_assoc 10000 U] at b
  have kp : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ rp : 0 < q*k)
  have ps : 0 < s := Nat.pos_of_mul_pos_left (hs.symm ▸ Nat.mul_pos pu dp : 0 < q*s)
  refine ⟨k,kp,s,ps,?_⟩
  intro n mn pr pt
  obtain ⟨size,low,high⟩ := (trial_bounds_site pu hm hn).2.2 n mn
  have l := Nat.mul_le_mul_right n (Nat.le_of_mul_le_mul_right a dp)
  have u := Nat.mul_le_mul_right n (Nat.le_of_mul_le_mul_right b dp)
  rw [Nat.mul_assoc,Nat.mul_assoc x,Nat.mul_assoc 10000] at l
  rw [Nat.mul_assoc,Nat.mul_assoc 10001,Nat.mul_assoc x] at u
  have hi := Nat.mul_le_mul ub ku
  refine ⟨?_,?_,?_⟩
  · rw [Nat.mul_add x]
    omega
  · have two := Nat.mul_le_mul_right M lb
    apply Nat.lt_of_mul_lt_mul_left (a:=x)
    rw [Nat.mul_add]
    omega
  · have p := site_large rd dr dp size
    have q' := site_large td dt dp size
    refine ⟨_,_,pr,pt,?_,?_,p,q'⟩
    · dsimp [s];ring
    · rw [← hs'];ring

theorem candidates {G m d t M D U Δ : ℕ} {a : ℝ}
    (site : Fin G → Fin m → ℕ) (up : 4 ≤ U) (dp : 0 < Δ)
    (small : U ≤ tower 240000) (tlo : 6 ≤ t)
    (high : U*(tower t+0+1) ≤ M)
    (sites : ∀ g i, 0 < site g i ∧ site g i ≤ D ∧ site g i ≤ U ∧ site g i ∣ U*Δ)
    (spacing : ∀ g l : Fin G, g.val < l.val → ValidDiff G d g l → ∀ i j : Fin m,
      ∃ x : ℕ, 2 ≤ x ∧ x ≤ 8 ∧ a*x ≤ (9996:ℝ)*2/10000 ∧
        (site l j - site g i) ∣ site g i ∧
        9999*(x*Δ) ≤ 10000*(site l j - site g i) ∧
        10000*(site l j - site g i) ≤ 10001*(x*Δ))
    (supply : ∀ N ≥ tower t, Scheme15Trial.Good d (fun z => U*Δ / site z.1 z.2) N) :
    Candidates (G*m) D a M := by
  have base : 1000000 ≤ tower t :=
    (by decide : 1000000 ≤ (10:ℕ)^10).trans (Scheme13ClosedGRHFar.onset_general tlo)
  have hm : 1000000*U ≤ M := by
    rw [Nat.mul_comm];exact (Nat.mul_le_mul_left _ (by omega)).trans high
  have pu : 0 < U := by omega
  obtain ⟨start,_,_⟩ := trial_bounds_site (N₀:=tower t) (R:=0) pu hm high
  obtain ⟨g,l,gl,v,i,j,Z,sub,sz,pr⟩ := supply _ start
  obtain ⟨x,lb,ub,score,sp⟩ := spacing g l gl v i j
  obtain ⟨rp,rd,ru,dr⟩ := sites g i
  obtain ⟨tp,td,_,dt⟩ := sites l j
  obtain ⟨b,bp,s,ps,f⟩ := raw_edge (N₀:=tower t) (R:=0) pu dp hm high lb ub rp tp ru rd td dr dt sp
  let F : ℕ → ℕ := fun n => s*n+b
  have inc : StrictMono F := fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h ps) _
  refine ⟨b,bp,Z.image F,?_,?_⟩
  · rw [card_image_of_injective _ inc.injective]
    have lower : M ≤ U * trialStart U M := by
      have a := Nat.lt_mul_div_succ (3999*(2*M)) (show 0<4000*U by positivity)
      rw [Nat.mul_succ, Nat.mul_assoc] at a
      unfold trialStart;omega
    have upper : trialStart U M ≤ M := by
      have a : 4000*(U*trialStart U M) ≤ 3999*(2*M) := by
        rw [← Nat.mul_assoc];exact Nat.mul_div_le _ _
      have b := Nat.mul_le_mul_right (trialStart U M) up
      omega
    exact sz.move Scheme15Trial.c_pos (by omega) (by omega)
      (pu.trans_le small) (lower.trans (Nat.mul_le_mul_right _ small))
      (upper.trans (Nat.le_self_pow (by decide) _))
  · intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    obtain ⟨lo,hi,pair⟩ := f (sub hn) (pr n hn).1 (pr n hn).2
    refine ⟨?_,hi,pair⟩
    have b : (9996:ℝ)*(2*M) ≤ 10000*(x*(F n:ℝ)) := by unfold F; exact_mod_cast lo
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (show 0 < x by omega) : (0:ℝ)<x)
    linarith only [b,mul_le_mul_of_nonneg_right score (Nat.cast_nonneg (α:=ℝ) M)]

theorem consecutive {G m d h t M D U Δ : ℕ} {a : ℝ}
    (site : Fin G → Fin m → ℕ) (up : 4 ≤ U) (dp : 0 < Δ)
    (small : U ≤ tower 240000) (hp : 30 ≤ h) (tlo : 6 ≤ t) (thi : t ≤ 240000)
    (sb : 2^256*D ≤ tower h) (big : 2^tower h ≤ M)
    (sites : ∀ g i, 0 < site g i ∧ site g i ≤ D ∧ site g i ≤ U ∧ site g i ∣ U*Δ)
    (spacing : ∀ g l : Fin G, g.val < l.val → ValidDiff G d g l → ∀ i j : Fin m,
      ∃ x : ℕ, 2 ≤ x ∧ x ≤ 8 ∧ a*x ≤ (9996:ℝ)*2/10000 ∧
        (site l j - site g i) ∣ site g i ∧
        9999*(x*Δ) ≤ 10000*(site l j - site g i) ∧
        10000*(site l j - site g i) ≤ 10001*(x*Δ))
    (supply : ∀ N ≥ tower t, Scheme15Trial.Good d (fun z => U*Δ / site z.1 z.2) N) :
    Many (G*m) a M := by
  have hd : 0 < D := by
    obtain ⟨g,_,_,_,i,_⟩ := supply _ le_rfl
    exact (sites g i).1.trans_le (sites g i).2.1
  have onset := stage_onset hd sb small hp thi big
  have high : U*(tower t+BThreshold D+1) ≤ M :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans onset)
  have bd : D*BThreshold D ≤ M := (Nat.le_add_left _ _).trans onset
  have low : U*(tower t+0+1) ≤ M :=
    (Nat.mul_le_mul_left U (by omega)).trans high
  exact (candidates site up dp small tlo low sites spacing supply).eliminate bd

end
end Erdos287.Scheme15

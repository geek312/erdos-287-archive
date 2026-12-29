import Erdos287.Scheme14Force

namespace Erdos287.Scheme14
open Filter Finset Real Scheme13Spacing
open private log_strict from Erdos287.Scheme9GRHIsolatedScales
noncomputable section
set_option maxHeartbeats 1500000

theorem abundant_interval {G d m : ℕ} {c : ℝ} (hdg : d ≤ G) (mp : 0 < m) (supply : Abundant G d m)
    (hc : 0 < c) (ht₀ : c*((G:ℝ)-d) < d) :
    ∃ (D : ℕ) (a : ℝ), 0 < D ∧ 0 < a ∧ ∀ᶠ Y : ℕ in atTop,
      ∃ b : ℕ, 0 < b ∧ b < D ∧ ∃ Z : Finset ℕ, Size (G*m) a Y Z.card ∧
        ∀ z ∈ Z, c*Y < z ∧ z < Y ∧ Pair D Y b z := by
  obtain ⟨t,ht,ht'⟩ := exists_between ht₀
  have tp : 0 < t := lt_of_le_of_lt (mul_nonneg hc.le (sub_nonneg.mpr (by exact_mod_cast hdg))) ht
  let p : Plan G d := {
    c := fun g => g.val/t
    nn := fun g => by positivity
    mono := by
      intro g h e
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr e) tp
    lower := fun _ _ => c
    upper := fun _ _ => 1
    fits := by
      intro g h e
      have a : (d:ℝ)+g.val ≤ h.val := by
        have : d + g.val ≤ h.val := by unfold edge at e; omega
        exact_mod_cast this
      have b : (h.val:ℝ) ≤ g.val + ((G:ℝ)-d) := by
        have : h.val ≤ g.val+(G-d) := by unfold edge at e; omega
        rw [← Nat.cast_sub hdg]
        exact_mod_cast this
      refine ⟨hc,zero_lt_one,?_,?_⟩
      · rw [← sub_div,← mul_div_assoc,div_lt_iff₀ tp,one_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) hc.le) ht
      · rw [one_mul,← sub_div,lt_div_iff₀ tp,one_mul]
        linarith }

  obtain ⟨D,w,hD,hw,v⟩ := force_many mp supply p
  refine ⟨D,w,hD,hw,?_⟩
  filter_upwards [v] with Y hY
  obtain ⟨g,h,_,b,hb,hb',Z,sz,H⟩ := hY
  refine ⟨b,hb,hb',Z,sz,fun z hz => ?_⟩
  obtain ⟨l,u,f⟩ := H z hz
  exact ⟨l,by simpa [p] using u,f⟩

theorem half_interval {c : ℝ} (hc : 0 < c) (hu : c < 1/3) :
    ∃ (K D : ℕ) (a : ℝ), 0 < K ∧ 0 < D ∧ 0 < a ∧ ∀ᶠ Y : ℕ in atTop,
      ∃ b : ℕ, 0 < b ∧ b < D ∧ ∃ Z : Finset ℕ, Size K a Y Z.card ∧
        ∀ z ∈ Z, c*Y < z ∧ z < Y ∧ Pair D Y b z := by
  obtain ⟨d,hd⟩ := exists_nat_gt (c/(1-3*c))
  have h1 : 0 < 1-3*c := by linarith
  have dp : 0 < (d:ℝ) := lt_trans (by positivity) hd
  have hdp : 0 < d := by exact_mod_cast dp

  obtain ⟨m,mp,s⟩ := (half_supply (G:=4*d+1) hdp (by omega)).exists
  have w : c*(((4*d+1:ℕ):ℝ)-d) < d := by
    push_cast
    linarith only [(div_lt_iff₀ h1).mp hd]
  obtain ⟨D,v,hD,hv,hh⟩ := abundant_interval (by omega) mp s hc w
  exact ⟨_,D,v,Nat.mul_pos (Nat.succ_pos _) mp,hD,hv,hh⟩

def Dense (ε : ℝ) (M : ℕ) (S : Finset ℕ) : Prop :=
  M ∈ S ∧ (∀ n ∈ S, 0 < n ∧ n ≤ M) ∧ log (3+ε) ≤ (mass S : ℝ) ∧
  ∀ a ∈ S, ∀ z : ℕ, a ≤ z → z < M → z ∈ S ∨ z+1 ∈ S

theorem Dense.meet {ε : ℝ} (he : 0 < ε) {M z : ℕ} {S : Finset ℕ}
    (h : Dense ε M S) (lo : 1/(3+ε)*M < z) (hi : z < M) : z ∈ S ∨ z+1 ∈ S := by
  obtain ⟨mem,H,v,gap⟩ := h
  have ne : S.Nonempty := ⟨M,mem⟩
  let a := S.min' ne
  refine gap a (min'_mem S ne) z ?_ hi
  by_contra! hz
  have mp : 0 < M := by omega
  have hp : 0 < z := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 1/(3+ε)*M) lo)
  have ha : 2 ≤ a := by omega
  have ham : a ≤ M := S.min'_le M mem
  have w : log (3+ε) ≤ ∑ n ∈ S, (1:ℝ)/n := by simpa [mass,one_div] using v
  have hu := w.trans (sum_le_sum_of_subset_of_nonneg
    (show S ⊆ Icc a M from fun n hn => mem_Icc.mpr ⟨S.min'_le n hn,(H n hn).2⟩)
    (f:=fun n : ℕ => (1:ℝ)/n) (by intros; positivity))
  rw [← add_sum_Ioc_eq_sum_Icc ham] at hu
  have p : (0:ℝ) < (a:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < a by omega))
  have u := (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    (hu.trans_lt (log_strict ha ham))
  have r : (z:ℝ) ≤ a-1 := by rw [le_sub_iff_add_le]; exact_mod_cast hz
  rw [div_mul_eq_mul_div,one_mul] at lo
  nlinarith [(lt_div_iff₀ p).mp u, (div_lt_iff₀ (by positivity : 0 < 3+ε)).mp lo]

theorem charge_pairs {ε : ℝ} (he : 0 < ε) {M b D : ℕ} {S Z : Finset ℕ}
    (hs : Dense ε M S) (h : ∀ z ∈ Z, 1/(3+ε)*M < z ∧ z < M ∧ Pair D M b z) :
    Z.card ≤ 2*(large D M S).card := by
  let P := large D M S
  have u : Z ⊆ P.image (fun p => b*p) ∪ P.image (fun p => (b+1)*p-1) := by
    intro z hz
    obtain ⟨lo,hi,p,q,hp,hq,e,f,r,s,j,k⟩ := h z hz
    rcases hs.meet he lo hi with w | w
    · exact mem_union_left _ (mem_image.mpr
        ⟨p,in_large hs.2.1 hp r j w (by rw [e]; exact dvd_mul_left _ _),e.symm⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨q,in_large hs.2.1 hq s k w (by rw [f]; exact dvd_mul_left _ _),by rw [← f]; omega⟩)
  rw [two_mul]
  exact (card_le_card u).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

theorem half_level_denominator_primes {ε : ℝ} (he : 0 < ε) :
    ∃ (K D : ℕ) (c : ℝ), 0 < K ∧ 0 < D ∧ 0 < c ∧
      (∀ᶠ M : ℕ in atTop, ∀ S, Dense ε M S → Size K c M (large D M S).card) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ M : ℕ in atTop, ∀ S, Dense ε M S →
        (M:ℝ)^(1-δ) ≤ (large D M S).card := by
  obtain ⟨K,D,a,hK,hD,ha,H⟩ := half_interval (c:=1/(3+ε)) (by positivity)
    (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)];linarith)
  have h : ∀ᶠ M : ℕ in atTop, ∀ S, Dense ε M S → Size K (a/2) M (large D M S).card := by
    filter_upwards [H] with M u S hs
    obtain ⟨b,_,_,Z,sz,all⟩ := u
    have hw : (Z.card:ℝ) ≤ 2*(large D M S).card := by exact_mod_cast charge_pairs he hs all
    have t := sz.trans (mul_le_mul_of_nonneg_right hw (pow_nonneg (loss_pos M).le _))
    unfold Size
    linarith
  refine ⟨K,D,a/2,hK,hD,by positivity,h,?_⟩
  intro δ hd
  filter_upwards [h,power_of_size hK (show 0 < a/2 by positivity) hd] with M t u S hs
  exact u _ (t S hs)

end
end Erdos287.Scheme14

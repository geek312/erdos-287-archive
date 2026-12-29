import Erdos287.PowerTest
/-! Soundness of the two integer primality checks. -/
namespace Erdos287.Power
open Erdos287Certificate
private theorem powModAux_eq (fuel a e m acc : ℕ) (hm : 0 < m)
    (he : e < 2 ^ fuel) (hacc : acc < m) :
    powModAux fuel a e m acc = (acc * a ^ e) % m := by
  induction fuel generalizing a e acc with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [h, powModAux, Nat.mod_eq_of_lt hacc]
  | succ f ih =>
    by_cases hz : e = 0
    · simp [hz, powModAux, Nat.mod_eq_of_lt hacc]
    rw [powModAux, if_neg hz]
    rw [pow_succ] at he
    have hhalf : e / 2 < 2 ^ f := by omega
    have hsquare := (Nat.mod_modEq (a * a) m).pow (e / 2)
    by_cases hodd : e % 2 = 1
    · rw [if_pos hodd, ih _ _ _ hhalf (Nat.mod_lt _ hm)]
      calc
        _ = ((acc * a) * (a * a) ^ (e / 2)) % m := (Nat.mod_modEq _ _).mul hsquare
        _ = _ := by
          have h : e = 2 * (e / 2) + 1 := by omega
          conv_rhs => rw [h]
          rw [pow_succ, pow_mul, sq]
          ring_nf
    · rw [if_neg hodd, ih _ _ _ hhalf hacc]
      calc
        _ = (acc * (a * a) ^ (e / 2)) % m := hsquare.mul_left acc
        _ = _ := by
          have h : e = 2 * (e / 2) := by omega
          conv_rhs => rw [h]
          rw [pow_mul, sq]

private theorem short_spec {n a e : ℕ} (hn : 1 < n) (he : e < 2^40) :
    shortPow a e n = 1 ↔ (a : ZMod n)^e = 1 := by
  have pos : 0 < n := by omega
  have hm : shortPow a e n = a^e % n := by
    rw [shortPow,powModAux_eq _ _ _ _ _ pos he (Nat.mod_lt _ pos)]
    calc
      _ = (1 * a ^ e) % n := (Nat.mod_modEq 1 n).mul ((Nat.mod_modEq a n).pow e)
      _ = _ := by rw [one_mul]
  rw [hm,← Nat.cast_pow,← Nat.cast_one (R := ZMod n),ZMod.natCast_eq_natCast_iff]
  change _ ↔ _ = 1 % n
  rw [Nat.mod_eq_of_lt hn]

private theorem factor_mem {q : ℕ} (hq : q.Prime) (fs : List ℕ) (hp : ∀ x ∈ fs, Nat.Prime x) (h : q ∣ fs.prod) :
    q ∈ fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one h).elim
  | cons x xs ih =>
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with hx|hx
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hp x (by simp))).mp hx))
    · exact List.mem_cons_of_mem x (ih (fun y hy => hp y (List.mem_cons_of_mem x hy)) hx)

private theorem node_sound {known : List ℕ} (hk : ∀ r ∈ known, Nat.Prime r)
    (v : Node) (hv : nodeOK known v = true) : v.1.Prime := by
  rcases v with ⟨p,a,fs⟩
  simp [nodeOK,List.all_eq_true] at hv
  obtain ⟨⟨⟨⟨hp,hb⟩,prod⟩,pow⟩,each⟩ := hv
  have he : p-1 < 2^40 := by omega
  refine lucas_primality p (a : ZMod p) ((short_spec hp he).mp pow) ?_
  intro r hr hd
  have mem := factor_mem hr fs (fun x hx => hk _ (each x hx).1) (by rwa [prod])
  have hl := (Nat.div_le_self (p-1) r).trans_lt he
  intro h
  exact (each r mem).2 ((short_spec hp hl).mpr h)

theorem certify_sound {q : ℕ} {known : List ℕ} (hk : ∀ r ∈ known, Nat.Prime r)
    {vs : List Node} (h : certify q known vs = true) : q.Prime := by
  induction vs generalizing known with
  | nil => exact hk _ (by simpa [certify] using h)
  | cons v vs ih =>
    rw [certify,Bool.and_eq_true] at h
    refine ih ?_ h.2
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact node_sound hk v h.1
    · exact hk r hr

private theorem prime_by_order {q s n : ℕ} (hq : q.Prime)
    (hn : 2 < n) (eqn : n = 6*q^s + 1) (big : n < (q^s)^2)
    (pow : 2^(6*q^s) ≡ 1 [MOD n])
    (cop : Nat.gcd ((2^(6*q^s/q) % n) - 1) n = 1) : n.Prime := by
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have dr : r ∣ n := Nat.minFac_dvd n
  let _ : Fact (Nat.Prime r) := ⟨hr⟩
  have pp : (2 : ZMod r)^(6*q^s) = 1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ r).mpr (pow.of_dvd dr)
  have nontriv : (2 : ZMod r)^(6*q^s/q) ≠ 1 := by
    intro ht
    have hm : 2^(6*q^s/q) ≡ 1 [MOD r] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ r).mp
      simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using ht
    let w := 2^(6*q^s/q) % n
    have hw : 1 ≡ w [MOD r] := hm.symm.trans ((Nat.mod_modEq _ n).of_dvd dr).symm
    have ww : 1 ≤ w := by
      have h : 1 % r = w % r := hw
      rw [Nat.mod_eq_of_lt hr.one_lt] at h
      exact h.trans_le (Nat.mod_le _ _)
    have g := Nat.dvd_gcd ((Nat.modEq_iff_dvd' ww).mp hw) dr
    exact hr.not_dvd_one (cop ▸ g)
  have nz : (2 : ZMod r) ≠ 0 := by
    intro h
    have ep : 6*q^s ≠ 0 := by have := hq.pos; positivity
    rw [h,zero_pow ep] at pp
    exact zero_ne_one pp
  let d := orderOf (2 : ZMod r)
  have de : d ∣ r-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  obtain ⟨a,ha⟩ := orderOf_dvd_of_pow_eq_one pp
  change 6*q^s = d*a at ha
  have ca : q.Coprime a := hq.coprime_iff_not_dvd.mpr (by
    rintro ⟨k,rfl⟩
    apply nontriv
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [ha,show d*(q*k)=q*(d*k) by ring,Nat.mul_div_cancel_left _ hq.pos]
    exact dvd_mul_right _ _)
  have qd : q^s ∣ d := (ca.pow_left s).dvd_of_dvd_mul_right
    (by rw [← ha]; exact dvd_mul_left _ _)
  have le := Nat.le_of_dvd (by have := hr.one_lt; omega : 0 < r-1) (qd.trans de)
  by_contra hc
  have small : r^2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
  exact (not_le.mpr big) ((Nat.pow_le_pow_left (by omega : q^s ≤ r) 2).trans small)

theorem orderOK_sound {q s : ℕ} (hq : q.Prime) (hs : 0 < s)
    (big : 6*q^s+1 < (q^s)^2) (ok : orderOK q (6*q^s) = true) : (6*q^s+1).Prime := by
  let z := 6*q^s
  let n := z+1
  let w := powModAux 7000 2 (z/q) n 1
  change orderOK q z = true at ok
  simp only [orderOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨hn,hz,he⟩,cop⟩,fin⟩ := ok
  change 2 < n at hn
  have hw : w = 2^(z/q)%n := by
    unfold w
    rw [powModAux_eq _ _ _ _ _ (by omega) ((Nat.div_le_self z q).trans_lt hz) (by omega),one_mul]
  have hfin : w^q % n = 1 := by
    change powModAux 40 w q n 1 = 1 at fin
    rwa [powModAux_eq _ _ _ _ _ (by omega) he (by omega),one_mul] at fin
  have dz : q ∣ z := dvd_mul_of_dvd_right (dvd_pow_self _ hs.ne') _
  refine prime_by_order hq hn rfl big ?_ ?_
  · have m : w ≡ 2^(z/q) [MOD n] := by rw [hw]; exact Nat.mod_modEq _ n
    have h := (m.pow q).symm
    rw [← pow_mul,Nat.div_mul_cancel dz] at h
    exact h.trans (show w^q ≡ 1 [MOD n] from hfin.trans (Nat.mod_eq_of_lt (by omega : 1<n)).symm)
  · change Nat.gcd (w-1) n = 1 at cop
    rwa [hw] at cop

end Erdos287.Power

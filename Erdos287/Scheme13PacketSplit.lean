import Erdos287.Scheme13Packing
import Erdos287.Scheme12WellFactorableCollapse

namespace Erdos287.Scheme13PacketSplit
open Finset Scheme9 Scheme13Packing
open scoped Classical
noncomputable section

variable {R S D : ℝ} {a b m : ℕ} {f : ArithmeticFunction ℝ}

theorem peel (ha : 0 < a) (hr : (a:ℝ) ≤ R) (hf : OneBounded f)
    (h : ∀ n, f n ≠ 0 → a ∣ n ∧ (n:ℝ) ≤ S*a) :
    Split R S f OneBounded := by
  let g : ArithmeticFunction ℝ :=
    ⟨fun n => if n = a then 1 else 0,by simp [ha.ne]⟩
  let k : ArithmeticFunction ℝ := ⟨fun n => f (a*n),by simp⟩
  have ge (n : ℕ) : g n = if n = a then 1 else 0 := rfl
  have ke (n : ℕ) : k n = f (a*n) := rfl
  refine ⟨g,k,?_,?_,?_,fun n => hf (a*n),?_⟩
  · intro n hn
    rw [ge] at hn
    split at hn
    · subst n; exact hr
    · contradiction
  · intro n hn
    have he := (h _ (show f (a*n) ≠ 0 from hn)).2
    rw [Nat.cast_mul,mul_comm] at he
    exact le_of_mul_le_mul_right he (by positivity)
  · intro n
    rw [ge]; split <;> simp
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  by_cases dv : a ∣ n
  · obtain ⟨c,rfl⟩ := dv
    rw [Finset.sum_eq_single (a,c)]
    · simp [ge,ke]
    · rintro ⟨u,v⟩ huv ne
      have hd := (Nat.mem_divisorsAntidiagonal.mp huv).1
      have nu : u ≠ a := by
        rintro rfl
        exact ne (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha hd))
      simp [ge,nu]
    · exact fun nh => False.elim (nh (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hn.ne_zero⟩))
  · rw [show f n = 0 from Classical.byContradiction fun he => dv (h n he).1]
    symm
    refine sum_eq_zero fun x hx => ?_
    have e : x.1 ≠ a := fun he => dv ⟨x.2,by
      rw [← he]; exact (Nat.mem_divisorsAntidiagonal.mp hx).1.symm⟩
    rw [ge,if_neg e,zero_mul]

theorem space (_hr : 1 ≤ R) (hs : 1 ≤ S) (eq : R*S = D) (hab : a*b = m)
    (ord : R * b ≤ S * a) {t : ℕ} (ht : (t:ℝ)^2 ≤ D*m) :
    (t:ℝ) ≤ S*a := by
  rw [← hab,← eq,Nat.cast_mul] at ht
  have hp : 0 ≤ S*a := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have up : (t:ℝ)^2 ≤ (S*a)^2 := by
    refine ht.trans ?_
    rw [show R*S*(a*b:ℝ) = R*b*(S*a) by ring,pow_two]
    exact mul_le_mul_of_nonneg_right ord hp
  nlinarith

theorem well (hf : OneBounded f)
    (hc : ∀ t, f t ≠ 0 → Anchor D t m) : WellFactorable D f := by
  intro R S hr hs eq
  by_cases hv : ∃ t, f t ≠ 0
  · obtain ⟨t,ht⟩ := hv
    have h := hc t ht
    obtain ⟨a,b,hab,hra,hsb⟩ := h.fit R S hr hs eq
    have hp := h.pos
    rw [← hab] at hp
    have ha : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul hp.ne')
    have hb : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul hp.ne')
    rcases le_total (R*b) (S*a) with ord|ord
    · apply peel ha hra hf
      exact fun u hu => ⟨(dvd_mul_right a b).trans (hab.symm ▸ (hc u hu).divides),
        space hr hs eq hab ord (hc u hu).tail⟩
    · have s : Split S R f OneBounded := by
        apply peel hb hsb hf
        exact fun u hu => ⟨(dvd_mul_left b a).trans (hab.symm ▸ (hc u hu).divides),
          space hs hr (by rw [mul_comm,eq]) (by rw [Nat.mul_comm,hab]) ord (hc u hu).tail⟩
      obtain ⟨u,v,p,q,g,l,e⟩ := s
      exact ⟨v,u,q,p,l,g,fun n hn => (e n hn).trans (by rw [mul_comm])⟩
  · exact peel (a:=1) one_pos (by simpa using hr) hf fun t ht => False.elim (hv ⟨t,ht⟩)

theorem admissible (hd : 1 ≤ D) (h : WellFactorable D f) : Admissible D f := by
  constructor
  · obtain ⟨g,k,hg,hk,_,_,e⟩ := h D 1 hd le_rfl (mul_one _)
    intro t ht n
    have s := hg.convolution hk t (by rwa [← e t ht])
    simpa using s
  · intro R S hr hs e
    obtain ⟨g,k,hg,hk,u,v,h⟩ := h R S hr hs e
    exact ⟨g,k,hg,hk,u.divisor,v.divisor,h⟩

end
end Erdos287.Scheme13PacketSplit

import Mathlib

/-! A finite packing dual for arbitrary real centres. Two sites are
forbidden together if their distance is in [1,E]. A grid of shifts
gives independent sets with exactly the same individual frequencies. -/
namespace Erdos287.Scheme13WindowDual
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] {E : ℝ} {c : ι → ℝ} {s L a b : ℕ}

def Independent (E : ℝ) (c : ι → ℝ) (I : Finset ι) :=
  ∀ x ∈ I, ∀ y ∈ I, ¬(1 ≤ c y - c x ∧ c y - c x ≤ E)

def period (s : ℕ) (E : ℝ) := s + ⌈s*E⌉₊
def offset (s : ℕ) (c : ι → ℝ) (x : ι) := ⌊(s:ℝ)*(c x + ∑ i, |c i|)⌋₊
def visits (s : ℕ) (E : ℝ) (c : ι → ℝ) (x : ι) :=
  (range s).image (fun r => (offset s c x + r) % period s E)
def panel (s : ℕ) (E : ℝ) (c : ι → ℝ) (j : ℕ) :=
  univ.filter (fun i => j ∈ visits s E c i)

theorem separated (h : a < b) (u : b < a+L) : a%L ≠ b%L := by
  intro he
  have v := (Nat.modEq_iff_dvd' h.le).mp (show a ≡ b [MOD L] from he)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) v
  omega

theorem offset_bounds (s : ℕ) (c : ι → ℝ) (x : ι) :
    (offset s c x:ℝ) ≤ s*(c x + ∑ i, |c i|) ∧
      s*(c x + ∑ i, |c i|) < offset s c x + (1:ℝ) := by
  have z := single_le_sum (f:=fun i => |c i|) (fun i _ => abs_nonneg _) (mem_univ x)
  have h : 0 ≤ c x + ∑ i, |c i| := by linarith [neg_le_abs (c x)]
  exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

theorem bands {x y : ι} (s : ℕ) (lo : 1 ≤ c y-c x) (hi : c y-c x ≤ E) :
    offset s c x + s ≤ offset s c y ∧
    offset s c y ≤ offset s c x + ⌈s*E⌉₊ := by
  obtain ⟨xa,xb⟩ := offset_bounds s c x
  obtain ⟨ya,yb⟩ := offset_bounds s c y
  have lo' : (offset s c x:ℝ)+s < offset s c y+(1:ℝ) := by
    linarith only [xa,yb,mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) s)]
  have hi' : (offset s c y:ℝ) < (offset s c x + (⌈s*E⌉₊:ℝ))+1 := by
    linarith only [ya,xb,Nat.le_ceil ((s:ℝ)*E),
      mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) s)]
  exact ⟨Nat.le_of_lt_succ (by exact_mod_cast lo'),Nat.le_of_lt_succ (by exact_mod_cast hi')⟩

theorem independent (s : ℕ) (E : ℝ) (c : ι → ℝ) (j : ℕ) : Independent E c (panel s E c j) := by
  rintro x hx y hy ⟨a,b⟩
  obtain ⟨r,hr,rfl⟩ := mem_image.mp (mem_filter.mp hx).2
  obtain ⟨t,ht,e⟩ := mem_image.mp (mem_filter.mp hy).2
  have h := bands s a b
  have := mem_range.mp hr
  have := mem_range.mp ht
  exact separated (a:=offset s c x+r) (b:=offset s c y+t)
    (by omega) (L:=period s E) (by unfold period; omega) e.symm

theorem visits_count (s : ℕ) (E : ℝ) (c : ι → ℝ) (x : ι) :
    (visits s E c x).card = s := by
  unfold visits
  rw [card_image_of_injOn,card_range]
  intro r hr t ht eq
  have h : s ≤ period s E := Nat.le_add_right _ _
  have rr := mem_range.mp hr
  have tt := mem_range.mp ht
  change (offset s c x+r)%period s E = (offset s c x+t)%period s E at eq
  rcases lt_trichotomy r t with a|a|a
  · exact False.elim (separated (by omega) (by omega) eq)
  · exact a
  · exact False.elim (separated (by omega) (by omega) eq.symm)

theorem balanced (hs : 0 < s) (E : ℝ) (c w : ι → ℝ) :
    (∑ j ∈ range (period s E), ∑ i ∈ panel s E c j, w i) = (s:ℝ) * ∑ i, w i := by
  have hp : 0 < period s E := lt_of_lt_of_le hs (Nat.le_add_right _ _)
  simp only [panel,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have sub : visits s E c x ⊆ range (period s E) := by
    intro j hj
    obtain ⟨r,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.mod_lt _ hp)
  rw [← sum_filter,show (range (period s E)).filter (· ∈ visits s E c x) =
    visits s E c x from by ext j; simp only [mem_filter,and_iff_right_iff_imp]; exact fun e => sub e]
  rw [sum_const,visits_count,nsmul_eq_mul]

theorem weighted (he : 0 ≤ E) (c w : ι → ℝ) {M : ℝ}
    (bound : ∀ I, Independent E c I → ∑ i ∈ I, w i ≤ M) :
    (∑ i, w i) ≤ (1+E)*M := by
  have hm : 0 ≤ M := by simpa using bound ∅ (by simp [Independent])
  by_contra! h
  let gap := (∑ i, w i) - (1+E)*M
  have hg : 0 < gap := sub_pos.mpr h
  obtain ⟨s,hs⟩ := exists_nat_gt (M/gap)
  have sp : 0 < s := by exact_mod_cast (lt_of_le_of_lt (div_nonneg hm hg.le) hs)
  have b : (s:ℝ)*(∑ i, w i) ≤ (period s E:ℝ)*M := by
    rw [← balanced sp E c w]
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (sum_le_sum (s:=range (period s E)) fun j _ => bound _ (independent s E c j))
  have hl : (period s E:ℝ) ≤ (1+E)*s + 1 := by
    unfold period
    push_cast
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ (s:ℝ)*E)]
  have a := (div_lt_iff₀ hg).mp hs
  unfold gap at a
  linarith only [b.trans (mul_le_mul_of_nonneg_right hl hm),a]

theorem count {G d : ℕ} (he : 0 ≤ E) (c : Fin G → ℝ)
    (bound : ∀ I, Independent E c I → I.card ≤ d) : (G:ℝ) ≤ (1+E)*d := by
  have v (I : Finset (Fin G)) (h : Independent E c I) :
      ∑ _i ∈ I, (1:ℝ) ≤ d := by simpa using bound I h
  simpa using weighted he c (fun _ => 1) v


end
end Erdos287.Scheme13WindowDual

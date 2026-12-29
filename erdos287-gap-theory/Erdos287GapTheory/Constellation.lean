import Mathlib

namespace Erdos287GapTheory.Constellation
open Finset

def lcmSet (s : Finset ℕ) : ℕ := s.lcm id
def step (s : Finset ℕ) (T : ℕ) : Finset ℕ := insert T (s.image (T + ·))
def D (q : ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | m+1 => step (D q m) (q m * lcmSet (D q m))
def scale (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => q m * lcmSet (D q m)

lemma mem_step {s : Finset ℕ} {T x : ℕ} :
    x ∈ step s T ↔ x=T ∨ ∃ u ∈ s, T+u=x := by simp [step]
lemma member_dvd {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : x ∣ lcmSet s :=
  Finset.dvd_lcm (f := id) hx
lemma lcm_pos {s : Finset ℕ} (hs : ∀ x ∈ s, 0 < x) : 0 < lcmSet s :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun x hx => (hs x hx).ne'))

theorem positive {q : ℕ → ℕ} (hq : ∀ m, 100 ≤ q m) (m : ℕ) : ∀ x ∈ D q m, 0 < x := by
  induction m with
  | zero => simp [D]
  | succ m ih =>
    intro x hx
    have hT : 0 < q m * lcmSet (D q m) := Nat.mul_pos (by have := hq m; omega) (lcm_pos ih)
    rcases mem_step.mp hx with rfl | ⟨u,hu,rfl⟩ <;> omega

theorem card_D {q : ℕ → ℕ} (hq : ∀ m, 100 ≤ q m) (m : ℕ) : (D q m).card = m+1 := by
  induction m with
  | zero => simp [D]
  | succ m ih =>
    let T := q m * lcmSet (D q m)
    have hn : T ∉ (D q m).image (T+·) := by
      rintro h
      obtain ⟨u,hu,he⟩ := mem_image.mp h
      have := positive hq m u hu
      omega
    change (insert T ((D q m).image (T+·))).card = _
    rw [card_insert_of_notMem hn,card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),ih]

theorem difference_divides (q : ℕ → ℕ) (m : ℕ) :
    ∀ u ∈ D q m, ∀ v ∈ D q m, u < v → (v-u) ∣ u ∧ (v-u) ∣ v := by
  induction m with
  | zero => simp [D]
  | succ m ih =>
    let T := q m * lcmSet (D q m)
    have hd (u : ℕ) (hu : u ∈ D q m) : u ∣ T :=
      dvd_mul_of_dvd_right (member_dvd hu) _
    intro u hu v hv h
    rcases mem_step.mp hu with rfl | ⟨x,hx,rfl⟩ <;> rcases mem_step.mp hv with rfl | ⟨y,hy,rfl⟩
    · omega
    · change (T+y-T) ∣ T ∧ (T+y-T) ∣ T+y
      simp only [Nat.add_sub_cancel_left]
      exact ⟨hd _ hy,dvd_add (hd _ hy) (dvd_refl _)⟩
    · omega
    · obtain ⟨h₁,h₂⟩ := ih x hx y hy (by omega)
      have ht := h₁.trans (hd _ hx)
      simpa only [Nat.add_sub_add_left] using And.intro (dvd_add ht h₁) (dvd_add ht h₂)

theorem difference_layer (q : ℕ → ℕ) (m : ℕ) :
    ∀ u ∈ D q m, ∀ v ∈ D q m, u < v → ∃ r < m, v-u ∈ D q r := by
  induction m with
  | zero => simp [D]
  | succ m ih =>
    intro u hu v hv h
    rcases mem_step.mp hu with rfl | ⟨x,hx,rfl⟩ <;> rcases mem_step.mp hv with rfl | ⟨y,hy,rfl⟩
    · omega
    · exact ⟨m,by omega,by simpa only [Nat.add_sub_cancel_left] using hy⟩
    · omega
    · obtain ⟨r,hr,hd⟩ := ih x hx y hy (by omega)
      exact ⟨r,by omega,by simpa only [Nat.add_sub_add_left] using hd⟩

theorem narrow {q : ℕ → ℕ} (hq : ∀ m, 100 ≤ q m) (m x : ℕ) (hx : x ∈ D q m) :
    scale q m ≤ x ∧ 100*x ≤ 101*scale q m := by
  cases m with
  | zero => simp [D] at hx; subst x; norm_num [scale]
  | succ m =>
    rcases mem_step.mp hx with rfl | ⟨u,hu,rfl⟩
    · simp [scale]; omega
    · have hu' := Nat.le_of_dvd (lcm_pos (positive hq m)) (member_dvd hu)
      have hb := Nat.mul_le_mul_right (lcmSet (D q m)) (hq m)
      simp only [scale]
      omega

theorem admissible (s : Finset ℕ) (W : ℕ) : ∀ p : ℕ, p.Prime →
    ∃ n : ℕ, ∀ d ∈ s, ¬p ∣ (W/d)*n+1 := by
  intro p hp
  exact ⟨0, fun _ _ => by simpa using hp.not_dvd_one⟩

theorem adjacent_identity {u v W : ℕ} (hu : u ∣ W) (hv : v ∣ W) (hlt : u<v)
    (hdu : v-u ∣ u) (hdv : v-u ∣ v) (n : ℕ) :
    (v/(v-u))*((W/v)*n+1) = (u/(v-u))*((W/u)*n+1)+1 := by
  let h := v-u
  have hp : 0 < h := by dsimp [h]; omega
  change (v/h)*((W/v)*n+1) = (u/h)*((W/u)*n+1)+1
  apply Nat.eq_of_mul_eq_mul_right hp
  have eu := Nat.div_mul_cancel hdu
  have ev := Nat.div_mul_cancel hdv
  change u/h*h=u at eu
  change v/h*h=v at ev
  have pu := Nat.div_mul_cancel hu
  have pv := Nat.div_mul_cancel hv
  calc
    _ = ((W/v)*v)*n+v := by
      calc
        _ = (W/v)*((v/h)*h)*n+(v/h)*h := by ring
        _ = _ := by rw [ev]
    _ = ((W/u)*u)*n+u+h := by rw [pu,pv]; dsimp [h]; omega
    _ = _ := by
      calc
        _ = ((u/h)*h)*((W/u)*n)+((u/h)*h)+h := by rw [eu]; ring
        _ = _ := by ring

end Erdos287GapTheory.Constellation

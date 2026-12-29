import Erdos287.GroupedConstruction

/-!
# Divisible profiles with distinct secant slopes

Sampling a divisible progression at powers of a sufficiently large base
forces each difference ending at a new point to dominate every earlier
difference. Secants with a common right endpoint are then distinguished
by subtracting their common part.
-/

namespace Erdos287.Scheme7

private theorem secant_right {G : ℕ} {b : Fin G → ℕ}
    (big : ∀ g h a c : Fin G, g.val < h.val → a.val < c.val → h.val < c.val →
      G * (b h - b g) < b c - b a)
    {g h a c : Fin G} (gh : g.val < h.val) (ac : a.val < c.val)
    (eq : (h.val-g.val)*(b c-b a) = (c.val-a.val)*(b h-b g)) : c.val ≤ h.val := by
  by_contra! hc
  have lo : b c - b a ≤ (h.val-g.val)*(b c-b a) := by
    simpa using Nat.mul_le_mul_right (b c-b a) (show 1 ≤ h.val-g.val by omega)
  have hi := Nat.mul_le_mul_right (b h-b g) (show c.val-a.val ≤ G by omega)
  have := big g h a c gh ac hc
  omega

private theorem secant_left {G : ℕ} {b : Fin G → ℕ}
    (mono : StrictMono b)
    (big : ∀ g h a c : Fin G, g.val < h.val → a.val < c.val → h.val < c.val →
      G * (b h - b g) < b c - b a)
    {g h a : Fin G} (ah : a.val < h.val)
    (eq : (h.val-g.val)*(b h-b a) = (h.val-a.val)*(b h-b g)) : a.val ≤ g.val := by
  by_contra! ga
  have lo : b h - b a ≤ (a.val-g.val)*(b h-b a) := by
    simpa using Nat.mul_le_mul_right (b h-b a) (show 1 ≤ a.val-g.val by omega)
  have hi := Nat.mul_le_mul_right (b a-b g) (show h.val-a.val ≤ G by omega)
  have bg : b g < b a := mono ga
  have ba : b a < b h := mono ah
  rw [show h.val - g.val = (h.val - a.val) + (a.val - g.val) by omega,
      show b h - b g = (b h - b a) + (b a - b g) by omega,
      Nat.add_mul, Nat.mul_add] at eq
  have := big g a a h ga ah ah
  omega

/-- The secant slopes of the profile are pairwise distinct. -/
theorem exists_profiles (G : ℕ) : ∃ b : Fin G → ℕ, StrictMono b ∧
    (∀ g h : Fin G, g.val < h.val → (b h - b g) ∣ b g) ∧
    ∀ g h a c : Fin G, g.val < h.val → a.val < c.val →
      (h.val-g.val)*(b c-b a) = (c.val-a.val)*(b h-b g) → g = a ∧ h = c := by
  let B := 2 * G + 2
  have Bgt : 1 < B := by dsimp [B]; omega
  have P : StrictMono (fun j : ℕ => B ^ j) := pow_right_strictMono₀ Bgt
  obtain ⟨x,T,tpos,xmono,_,pairs⟩ := Scheme5.exists_divisible_progression (B^G)
  let b (g : Fin G) := x (B^g.val)
  have mono : StrictMono b := fun _ _ ij => xmono (P ij)
  have span (i j : Fin G) (ij : i.val < j.val) :=
    pairs _ _ (P ij) (P.monotone j.isLt.le)
  refine ⟨b, mono, fun g h gh => (span g h gh).1, ?_⟩
  have big (g h a c : Fin G) (gh : g.val < h.val) (ac : a.val < c.val)
      (hc : h.val < c.val) : G * (b h - b g) < b c - b a := by
    let r := max h.val a.val
    have hp : B^h.val ≤ B^r := P.monotone (le_max_left _ _)
    have ap : B^a.val ≤ B^r := P.monotone (le_max_right _ _)
    have gp : 1 ≤ B^g.val := Nat.one_le_pow _ _ (by omega)
    have ghp : B^g.val < B^h.val := P gh
    have grow : B^r * B ≤ B^c.val := by
      rw [← pow_succ]
      exact P.monotone (show r + 1 ≤ c.val by unfold r; omega)
    have room : (G+1) * B^r ≤ B^c.val := by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_left _ (show G+1 ≤ B by dsimp [B]; omega)).trans grow
    rw [Nat.succ_mul] at room
    have gap : G * B^r ≤ B^c.val - B^a.val := by omega
    have sm : b h - b g < T * B^r :=
      (span g h gh).2.2.trans_le (Nat.mul_le_mul_left T
        (show B^h.val - B^g.val + 1 ≤ B^r by omega))
    have lg : T * (B^c.val - B^a.val) ≤ b c - b a := (span a c ac).2.1
    calc
      _ < G * (T * B^r) := Nat.mul_lt_mul_of_pos_left sm (by omega)
      _ = T * (G * B^r) := Nat.mul_left_comm _ _ _
      _ ≤ _ := (Nat.mul_le_mul_left T gap).trans lg
  intro g h a c gh ac eq
  have eqh : h = c :=
    Fin.ext (le_antisymm (secant_right big ac gh eq.symm) (secant_right big gh ac eq))
  subst c
  exact ⟨Fin.ext (le_antisymm (secant_left mono big gh eq.symm) (secant_left mono big ac eq)), rfl⟩

private theorem hasBound (G : ℕ) : ∃ H : ℕ, ∃ b : Fin G → ℕ,
    (∀ g, b g ≤ H) ∧ StrictMono b ∧
    (∀ g h : Fin G, g.val < h.val → (b h - b g) ∣ b g) ∧
    ∀ g h a c : Fin G, g.val < h.val → a.val < c.val →
      (h.val-g.val)*(b c-b a) = (c.val-a.val)*(b h-b g) → g = a ∧ h = c := by
  obtain ⟨b, hb⟩ := exists_profiles G
  exact ⟨Finset.univ.sup b, b, fun g => Finset.le_sup (f := b) (Finset.mem_univ g), hb⟩

/-- Least height found by searching the finite boxes of group profiles. -/
noncomputable def profileHeight (G : ℕ) : ℕ := by
  classical
  exact Nat.find (hasBound G)

theorem bounded_profiles (G : ℕ) : ∃ b : Fin G → ℕ,
    (∀ g, b g ≤ profileHeight G) ∧ StrictMono b ∧
    (∀ g h : Fin G, g.val < h.val → (b h - b g) ∣ b g) ∧
    ∀ g h a c : Fin G, g.val < h.val → a.val < c.val →
      (h.val-g.val)*(b c-b a) = (c.val-a.val)*(b h-b g) → g = a ∧ h = c := by
  classical
  exact Nat.find_spec (hasBound G)

private def elevenOffset (g : Fin 11) : ℕ :=
  match g.val with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 9
  | 4 => 17
  | 5 => 45
  | 6 => 1665
  | 7 => 29985
  | 8 => 623745
  | 9 => 3466305
  | _ => 10300545

private def elevenPoint (g : Fin 11) : ℕ :=
  elevenOffset g +
    1634080324994767470350446691453899017630380280381554286019629035996225158711173138448659581898672990160722188218197668364457912003455

set_option maxHeartbeats 4000000 in
private theorem eleven_secants :
    ∀ g h a c : Fin 11, g.val < h.val → a.val < c.val →
      (h.val-g.val)*(elevenOffset c-elevenOffset a) =
      (c.val-a.val)*(elevenOffset h-elevenOffset g) → g = a ∧ h = c := by
  decide +kernel

/-- An explicit integer translate for the eleven-group profile. -/
theorem profileHeight_eleven : profileHeight 11 ≤ 2^440 := by
  classical
  unfold profileHeight
  apply Nat.find_min'
  refine ⟨elevenPoint, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · exact fun {g h} gh =>
      (show ∀ i j : Fin 11, i < j → elevenPoint i < elevenPoint j by decide +kernel) g h gh
  · decide +kernel
  · intro g h a c gh ac eq
    simp only [elevenPoint, Nat.add_sub_add_right] at eq
    exact eleven_secants g h a c gh ac eq

end Erdos287.Scheme7

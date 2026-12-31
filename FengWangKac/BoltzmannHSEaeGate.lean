import FengWangKac.BoltzmannHSEaeSlab

/-! # Cubically tapered spatial contacts and displacement costs -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

def gate (X : ℝ) (x : Velocity) := localizer X x ^ 3

def shield (X ρ : ℝ) (x : Velocity) := max (localizer X x) ρ ^ 3

theorem gate_nn (X : ℝ) (x : Velocity) : 0 ≤ gate X x :=
  pow_nonneg (loc_mem _ _).1 _

theorem gate_le (X : ℝ) (x : Velocity) : gate X x ≤ 1 :=
  pow_le_one₀ (loc_mem _ _).1 (loc_mem _ _).2

theorem gate_shift (X : ℝ) (x y : Velocity) :
    gate X x ≤ 8*gate X y+8*‖x-y‖^3 := by
  have h := loc_shift X x y
  unfold gate
  rcases le_total (localizer X y) ‖x-y‖ with hh|hh
  · have he := pow_le_pow_left₀ (loc_mem X x).1
      (show localizer X x ≤ 2*‖x-y‖ by linarith) 3
    linarith [pow_nonneg (loc_mem X y).1 3]
  have he := pow_le_pow_left₀ (loc_mem X x).1
    (show localizer X x ≤ 2*localizer X y by linarith) 3
  linarith [pow_nonneg (norm_nonneg (x-y)) 3]

theorem shield_nn (X ρ : ℝ) (x : Velocity) : 0 ≤ shield X ρ x :=
  pow_nonneg ((loc_mem _ _).1.trans (le_max_left _ _)) _

theorem shield_bound (hρ : 0 ≤ ρ) (X : ℝ) (x : Velocity) :
    shield X ρ x ≤ gate X x + ρ^3 := by
  unfold shield
  rcases le_total (localizer X x) ρ with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (gate_nn _ _)
  rw [max_eq_left h]
  exact le_add_of_nonneg_right (by positivity)

theorem gate_small (h : ‖x-y‖ ≤ ρ) (X : ℝ) :
    gate X x ≤ 8*shield X ρ y := by
  have hz : localizer X x ≤ 2*max (localizer X y) ρ := by
    linarith [loc_shift X x y,le_max_left (localizer X y) ρ,le_max_right (localizer X y) ρ]
  exact (pow_le_pow_left₀ (loc_mem _ _).1 hz 3).trans_eq (by unfold shield; ring)

theorem gate_gap (hρ : 0 < ρ) (h : ‖x-y‖ ≤ ρ) (X : ℝ) :
    |gate X x-gate X y| ≤ 7*(‖x-y‖/ρ)*shield X ρ y := by
  let M := max (localizer X y) ρ
  have ha := (loc_mem X x).1
  have hb := (loc_mem X y).1
  have hu : localizer X y ≤ M := le_max_left _ _
  have ht : ρ ≤ M := le_max_right _ _
  have hp : localizer X x ≤ 2*M := by linarith [loc_shift X x y]
  have hn : |localizer X x-localizer X y| ≤ ‖x-y‖ := by
    have hz := loc_shift X y x
    rw [norm_sub_rev] at hz
    exact abs_le.mpr ⟨by linarith,by linarith [loc_shift X x y]⟩
  have hm : 0 < M := hρ.trans_le ht
  have hl : localizer X x ^ 2 + localizer X x * localizer X y + localizer X y ^ 2 ≤
      (2*M)^2+2*M*M+M^2 := by gcongr
  unfold gate
  rw [show localizer X x ^ 3-localizer X y ^ 3 =
    (localizer X x-localizer X y)*(localizer X x^2+localizer X x*localizer X y+
      localizer X y^2) by ring,abs_mul,abs_of_nonneg
      (show 0 ≤ localizer X x^2+localizer X x*localizer X y+localizer X y^2 by positivity)]
  refine (mul_le_mul hn hl (by positivity) (norm_nonneg _)).trans ?_
  change _ ≤ 7 * _ * M^3
  exact le_trans (le_of_eq (by field_simp; ring)) (mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ 7 * (‖x-y‖/ρ) * M^2) |>.trans_eq (by ring))

def tapered (X : ℝ) (ψ f : Velocity → ℝ) (x : Velocity) := gate X x * sample ψ f x

structure Top (X : ℝ) (ψ f : Velocity → ℝ) (x : Velocity) : Prop where
  inside : ‖x‖ ≤ X
  maximal : ∀ y, tapered X ψ f y ≤ tapered X ψ f x

structure Cap (f : Velocity → ℝ) (X r B Z : ℝ) : Prop where
  radius : 0 < r
  positive : 0 ≤ Z
  ceiling : ∀ y, tapered X (cone r) f y ≤ Z
  reserve : B*r^2*(√r)^3 ≤ Z

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

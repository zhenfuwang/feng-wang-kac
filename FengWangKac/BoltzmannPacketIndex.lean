import FengWangKac.BoltzmannPacketScale

/-! # Selecting a geometric packet scale at every sufficiently large population -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}

def threshold (j : ℕ) := 16*scale j ^ 2

theorem threshold_top : Tendsto threshold atTop atTop :=
  ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp scale_top).const_mul_atTop (by norm_num)

theorem threshold_strict : StrictMono threshold := by
  intro j k hj
  have hi := scale_strict hj
  have hp := scale_pos j
  unfold threshold
  nlinarith

theorem threshold_exists (n : ℕ) : ∃ j : ℕ, log n < threshold (j+1) :=
  ((threshold_top.comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop (log n))).exists

def index (n : ℕ) := Nat.find (threshold_exists n)

theorem index_upper (n : ℕ) : log n < threshold (index n + 1) :=
  Nat.find_spec (threshold_exists n)

theorem log_population : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem index_top : Tendsto index atTop atTop := by
  apply tendsto_atTop.2
  intro j
  filter_upwards [log_population.eventually (eventually_ge_atTop (threshold j))] with n hn
  have hle := threshold_strict.lt_iff_lt.mp (hn.trans_lt (index_upper n))
  omega

theorem index_lower : ∀ᶠ n : ℕ in atTop, threshold (index n) ≤ log n := by
  filter_upwards [index_top.eventually (eventually_ge_atTop 1)] with n hn
  have hm := Nat.find_min (threshold_exists n) (m := index n - 1)
    (show index n - 1 < index n by omega)
  rw [Nat.sub_add_cancel hn] at hm
  exact le_of_not_gt hm

def radius (n : ℕ) := scale (index n)

theorem radius_top : Tendsto radius atTop atTop := scale_top.comp index_top

theorem radius_one (n : ℕ) : 1 ≤ radius n := scale_one _
theorem radius_pos (n : ℕ) : 0 < radius n := scale_pos _

theorem radius_upper : ∀ᶠ n : ℕ in atTop, 16*radius n ^ 2 ≤ log n := index_lower

theorem radius_lower (n : ℕ) : log n < 16*1000^2*radius n ^ 2 := by
  have h := index_upper n
  rw [threshold,scale_succ] at h
  unfold radius
  convert h using 1
  ring

theorem cube_log (n : ℕ) : log n ^ 3 ≤ (16*1000^2)^3*radius n ^ 6 := by
  by_cases hp : 0 < n
  · have h := pow_le_pow_left₀ (log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hp))
      (radius_lower n).le 3
    convert h using 1
    ring
  · have h : n = 0 := by omega
    subst n
    simp only [Nat.cast_zero,log_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    positivity

end Packets

end FengWangKac.Boltzmann

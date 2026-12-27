import FengWangKac.BoltzmannHighMark

/-! # Excess and logarithm estimates localized by an incoming energy band -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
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

structure OuterBand (W : Rate) (γ m : ℝ) : Prop where
  one : 1 ≤ m
  small : SmallChanges W
  outside : ∀ z : Event, W z ≠ 0 → ¬DiagonalZone γ z.1
  size : ∀ z : Event, W z ≠ 0 → pairSize z.1 ∈ Icc m (2*m)

theorem OuterBand.active (hz : OuterBand W γ m) (hf : LogSlice f c C a A L) :
    ActiveLog W f := by
  refine ⟨2*L*√(2*m),fun p σ hs => ?_⟩
  have hl := hf.logControl.nonneg
  have hm := hz.size _ hs
  refine (hf.log_shift p σ).trans ((mul_le_of_le_one_right (by positivity)
    ((shift_le_deflection p σ).trans (hz.small _ hs))).trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm.2) (by positivity)

theorem OuterBand.excess (hz : OuterBand W γ m) (hγ : VerySoft γ)
    (h : SoftPart b γ W K) (hf : LogSlice f c C a A L) (hd : 0 < δ)
    (hB : outerCost γ L b.betaTwo δ ≤ B) (p : Pair) :
    |Boltzmann.excess W f p| ≤ B / bandTail δ m * eitherMark m p := by
  have hn := (outerCost_nonneg hγ hf.logControl.nonneg b.second_pos.le hd).trans hB
  have he := bandTail_pos δ m
  by_cases hp : ∃ σ, W (p,σ) ≠ 0
  · obtain ⟨σ,hσ⟩ := hp
    have hm := hz.size _ hσ
    refine (hf.outer_gain hγ h hz.small hd (hz.outside _ hσ) hm.2).trans ?_
    rw [bandTail,Real.exp_neg,div_inv_eq_mul]
    exact (mul_le_mul_of_nonneg_right hB (exp_pos _).le).trans
      (le_mul_of_one_le_right (by positivity) (eitherMark_one hm.1))
  push Not at hp
  simp only [Boltzmann.excess,hp,zero_mul,integral_zero,abs_zero]
  exact mul_nonneg (div_nonneg hn he.le) (eitherMark_nonneg _ _)

def bandGrowth (s m : ℝ) := m * m^(-s)

theorem bandGrowth_pos (s : ℝ) (hm : 1 ≤ m) : 0 < bandGrowth s m := by
  have hp := zero_lt_one.trans_le hm
  unfold bandGrowth
  positivity

theorem bandGrowth_one (hs : s ≤ 1) (hm : 1 ≤ m) : 1 ≤ bandGrowth s m := by
  rw [bandGrowth,mul_comm,← Real.rpow_add_one (one_pos.trans_le hm).ne']
  exact Real.one_le_rpow hm (by linarith)

end FengWangKac.Boltzmann

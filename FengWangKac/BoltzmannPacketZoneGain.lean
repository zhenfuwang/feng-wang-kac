import FengWangKac.BoltzmannPacketGainDrift

/-! # Gain entering the remote zone is controlled by the opposite-packet intensity -/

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
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
open Uniformization
variable {k₁ k₂ k₃ D₁ D₂ D₃ Q₀ P₀ γ₀ A₅ A₆ L₅ L₆ M₅ M₆ : ℝ}
variable {π₀' : Measure Pair} {m₀ : ℝ → ℝ} {S₃ S₄ : Set Pair}
variable {F₁ F₂ : Pair → ℝ} {v₁ v₂ : Velocity} {P' : Set Velocity}
variable {d₁ d₂ d₃ Q₁ Q₂ : ℝ}

theorem zone_far (hr : 0 < R) : zone R ⊆ separated (7*R/10) :=
  fun _ hv s => le_trans (by linarith) (hv.2.2 s)

theorem zone_drift [IsProbabilityMeasure μ] (hw : Clock W L)
    (hd : ∀ z, W z ≤ full b γ z) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hr : 0 < R) (hs : Split μ R M) :
    meanPair (above (both W (mark (zone R)))) μ μ ≤
      2*(stripCost ν₀ D M * intensity γ R) + 2*(M * exp (-40*R^2))*(2*L) := by
  have hm := mark_meas (zone_meas R)
  have hu := mark_norm (zone R)
  have ht : UnitTest (mark (zone R)) (zone R) := by
    refine ⟨fun v => ⟨mark_nonneg _ _,mark_le _ _⟩,?_⟩
    intro v hv
    by_contra hn
    exact hv (indicator_of_notMem hn _)
  exact hs.total hr (hw.response hb hd hr (zone_far hr) (zone_meas R) hm hu ht)
    (mul_nonneg (by norm_num) hw.positive.le)
    ((hw.both_rows hm hu).above le_rfl) hb hγ.nonpos

theorem zone_mass [IsProbabilityMeasure μ] (hr : 0 < R) (ht : t ∈ window R)
    (hs : AtScale μ R α M) (he : Close ν μ (K*t)) :
    ν.real (zone R) ≤ (1+K)*t := by
  have hu := (measureReal_mono ((zone_far hr).trans (high_subset hr))).trans hs.transverse
  have h := (tiny_le ht).trans (mul_le_of_le_one_right (time_bounds ht).1.le
    (exp_le_one_iff.mpr (by nlinarith)))
  linarith [(abs_le.mp (close_mass he (zone_meas R))).2]

def zoneFactor (ν D M : ℝ) := 2*|stripCost ν D M|+2

theorem zoneFactor_pos (ν D M : ℝ) : 0 < zoneFactor ν D M := by
  unfold zoneFactor
  positivity

theorem zone_gain [IsProbabilityMeasure μ] (hw : Clock W L) (hd : ∀ z, W z ≤ full b γ z)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (hK : 0 ≤ K) :
    ∀ᶠ R in atTop, ∀ t ∈ window R, ∀ f, AtScale μ R α M →
      PositiveDensity f → Close (velocityLaw f) μ (K*t) →
      (∫ v in zone R, gainMarginal W f v) ≤ zoneFactor ν₀ D M * intensity γ R := by
  let B := 2*(2*L)*K + L*(1+K)
  have hL := hw.positive
  have hB : 0 ≤ B := by unfold B; positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),
    negligible hγ 0 B (by norm_num : (2:ℝ) < 12) zero_lt_one,
    negligible hγ 0 (2*M*(2*L)) (by norm_num : (2:ℝ) < 40) zero_lt_one]
    with R hr ht' hm
  simp only [pow_zero,mul_one,one_mul] at ht' hm
  intro t ht f hs hf he
  have h₁ := (mul_le_mul_of_nonneg_left ht.2 hB).trans ht'
  have h₂ := mul_le_mul_of_nonneg_left (zone_mass hr ht hs he) hL.le
  have h₃ := zone_drift hw hd hb hγ hr hs.split.some
  have h₄ := mul_le_mul_of_nonneg_right (le_abs_self (stripCost ν₀ D M)) (intensity_pos γ hr).le
  refine (compare_marginal hw hf he (zone_meas R)).trans ?_
  unfold zoneFactor
  unfold B at h₁
  linarith

end Packets

end FengWangKac.Boltzmann

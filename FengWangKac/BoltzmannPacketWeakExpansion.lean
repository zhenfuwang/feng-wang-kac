import FengWangKac.BoltzmannPacketCovers

/-! # The uniform small-time tests follow from the weak equation and the transverse initial tail -/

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

theorem time_contained (hT : 0 < T) :
    ∀ᶠ R in atTop, ∀ t ∈ window R, t ∈ Icc (0:ℝ) T := by
  have hx := polynomial_absorb 0 1 (by norm_num : (0:ℝ) < 12) hT
  simp only [pow_zero,one_mul] at hx
  filter_upwards [hx] with R hr t ht
  exact ⟨(time_bounds ht).1.le,ht.2.trans hr⟩

theorem high_subset (hr : 0 < R) : separated (7*R/10) ⊆ separated (R/2) :=
  fun _ hv s => le_trans (by linarith) (hv s)

theorem outer_high (hr : 100 ≤ R) (hz : z ∈ zone R) :
    Metric.closedBall z (146/R) ⊆ separated (7*R/10) := by
  apply ball_high hz
  rw [div_le_iff₀ (by linarith : 0 < R)]
  nlinarith

theorem Early.expansion (he : Early b γ curve μ T L D) (hb : PowerAngles b β ν₀ (π/2) l K)
    (hγ : VerySoft γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ R in atTop, μ.real (separated (R/2)) ≤ tiny R →
      ∀ t ∈ window R, Expansion μ (curve t) b γ R t B := by
  haveI := he.initial_prob
  obtain ⟨A,hA,hc⟩ := uniform_tests
  have hp := rowCost_pos b γ (he.bounded 0 ⟨le_rfl,he.time.le⟩).nonneg
  let B := max (A*rowCost b γ D) (2*(A*rowCost b γ D)*L)
  refine ⟨B,le_trans (mul_nonneg hA hp.le) (le_max_left _ _),?_⟩
  filter_upwards [eventually_ge_atTop (100:ℝ),time_contained he.time] with R hr hT hi t ht
  have hR : 0 < R := by linarith
  have hu := hT t ht
  have hm : μ.real (separated (7*R/10)) ≤ tiny R :=
    (measureReal_mono (high_subset hR)).trans hi
  obtain ⟨h₁,h₂⟩ := hc R (by linarith)
  refine ⟨he.probe hb hγ hR hu (time_bounds ht).2 (zone_meas R) (separated_meas _)
    (Subset.refl _) h₁ hA hm (le_max_left _ _) (le_max_right _ _),?_⟩
  intro z hz
  exact he.probe hb hγ hR hu (time_bounds ht).2 measurableSet_closedBall measurableSet_closedBall
    (outer_high hr hz) (h₂ z) hA ((measureReal_mono (outer_high hr hz)).trans hm)
      (le_max_left _ _) (le_max_right _ _)

theorem Early.concentration (he : Early b γ curve μ T L D) (hb : PowerAngles b β ν₀ (π/2) l K)
    (hγ : VerySoft γ) (hM : 0 ≤ M) :
    ∀ᶠ R in atTop, μ.real (separated (R/2)) ≤ tiny R → Split μ R M →
      ∀ t ∈ window R, Concentration (curve t) R (t*intensity γ R) (concentrationCost ν₀ K M) := by
  obtain ⟨B,hB,hu⟩ := he.expansion hb hγ
  filter_upwards [hu,expansion_concentration hγ hb hB hM] with R h h' hi hs t ht
  exact h' t ht μ _ hs (h hi t ht)

end Packets

end FengWangKac.Boltzmann

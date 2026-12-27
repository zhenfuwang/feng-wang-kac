import FengWangKac.BoltzmannPacketInformation

/-! # Agreement of the extended and ordinary gain coefficients -/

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

theorem marginal_support (hw : W.pair.Bounded L) (hf : PlainDensity f) (hm : Measurable f) :
    ∀ᵐ p : Pair, gainMarginal W f p.1 ≠ 0 ∨ averagedGain W f p = 0 := by
  have hi : Integrable (averagedGain W f) (volume.prod volume) := hf.gain_int hw
  have hs : MeasurableSet {p : Pair | gainMarginal W f p.1 ≠ 0 ∨ averagedGain W f p = 0} :=
    (measurableSet_eq_fun ((gainMarginal_measurable W hm).comp measurable_fst)
      measurable_const).compl.union (measurableSet_eq_fun (measurable_averagedGain hm W)
      measurable_const)
  refine (Measure.ae_prod_iff_ae_ae hs).mpr ?_
  filter_upwards [hi.prod_right_ae] with v hv
  by_cases h : gainMarginal W f v = 0
  · have hh := (integral_eq_zero_iff_of_nonneg (fun w => hf.gain_pos W (v,w)) hv).mp h
    exact hh.mono fun _ hx => Or.inr hx
  exact ae_of_all _ fun _ => Or.inl h

theorem information_real (hw : W.pair.Bounded L) (hf : PositiveDensity f)
    (hm : Measurable f) (hi : Integrable (gainQuotient W f R)) :
    information W f R = ENNReal.ofReal (gainInformation W f R) := by
  rw [information,gainInformation,ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (gainQuotient_nonneg W hf R))]
  refine lintegral_congr_ae ?_
  filter_upwards [marginal_support hw (plain hf) hm] with p hp
  unfold informationIntegrand gainQuotient
  split_ifs
  · rcases hp with ha|ha
    · exact (ENNReal.ofReal_div_of_pos (mul_pos
        (lt_of_le_of_ne (gainMarginal_nonneg W hf _) (Ne.symm ha)) (hf.pos _))).symm
    simp [ha]
  simp

end Packets

end FengWangKac.Boltzmann

import FengWangKac.BoltzmannPacketWeakExpansion

/-! # The lower theorem for all bounded weak evolutions from packet data -/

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

structure AtScale (μ : Measure Velocity) (R α M : ℝ) : Prop where
  right : α * packetMass R ≤ μ.real (first R)
  left : α * packetMass R ≤ μ.real (second R)
  transverse : μ.real (separated (R/2)) ≤ tiny R
  split : Nonempty (Split μ R M)

def Data (μ : Measure Velocity) : Prop :=
  ∃ α M : ℝ, 0 < α ∧ 0 ≤ M ∧ ∀ᶠ j in atTop, AtScale μ (scale j) α M

theorem density_mass (hf : PositiveDensity f) (hm : MeasurableSet H₁) :
    (velocityLaw f).real H₁ = ∫ v in H₁, f v := by
  rw [Measure.real,velocityLaw,withDensity_apply _ hm,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun v => (hf.pos v).le))
      hf.integrable.integrableOn.aestronglyMeasurable]

theorem AtScale.input (ha : AtScale (velocityLaw f) R α M) (hf : PositiveDensity f) :
    InputBounds f R α := by
  refine ⟨ha.right.trans_eq (density_mass hf (first_open _).measurableSet),
    ha.left.trans_eq (density_mass hf (second_open _).measurableSet),?_⟩
  rw [← density_mass hf (separated_meas _)]
  exact ha.transverse.trans (exp_le_exp.mpr (by nlinarith))

theorem Early.lower (he : Early b γ curve (velocityLaw f) T L D)
    (hf : LogSlice f c C a A B) (hD : Data (velocityLaw f))
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ) :
    Lower (fun _ hn => hf.datum.solution hn hb.folded hγ.nonpos) (fun _ => curve) γ := by
  obtain ⟨α,M,hα,hM,hi⟩ := hD
  refine logarithmic_obstruction hf hγ hb hα (hi.mono fun _ hx => hx.input hf.density)
    (M := concentrationCost ν₀ K M) ?_
  filter_upwards [hi,scale_top.eventually (he.concentration hb hγ hM),
    scale_top.eventually (time_contained he.time)] with j hj hc ht t hw n _
  exact ⟨he.probability t (ht t hw),hc hj.transverse hj.split.some t hw⟩

theorem DensityStart.lower (he : DensityStart b γ u f T L D)
    (hf : LogSlice f c C a A B) (hD : Data (velocityLaw f))
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ) :
    Lower (fun _ hn => hf.datum.solution hn hb.folded hγ.nonpos)
      (fun _ t => velocityLaw (u t)) γ :=
  he.early.lower hf hD hb hγ

end Packets

end FengWangKac.Boltzmann

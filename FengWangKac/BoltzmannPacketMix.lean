import FengWangKac.BoltzmannPacketOpposite

/-! # Exact splitting of symmetric integrals for mixtures of finite laws -/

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

def meanPair (G : Pair → ℝ) (μ ν : Measure Velocity) := ∫ p, G p ∂μ.prod ν

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem symmetric_mean (hs : ∀ p, G₁ p.swap = G₁ p) :
    meanPair G₁ ν μ = meanPair G₁ μ ν := by
  unfold meanPair
  rw [← integral_prod_swap G₁]
  simp only [hs]

theorem split_integrable (hi : Integrable G₁ ((μ+ν).prod (μ+ν))) :
    (Integrable G₁ (μ.prod μ) ∧ Integrable G₁ (μ.prod ν)) ∧
    (Integrable G₁ (ν.prod μ) ∧ Integrable G₁ (ν.prod ν)) := by
  rw [Measure.add_prod] at hi
  simpa only [Measure.prod_add,integrable_add_measure] using hi

theorem split_mean (hs : ∀ p, G₁ p.swap = G₁ p) (hi : Integrable G₁ ((μ+ν).prod (μ+ν))) :
    meanPair G₁ (μ+ν) (μ+ν) =
      meanPair G₁ μ μ + 2 * meanPair G₁ μ ν + meanPair G₁ ν ν := by
  obtain ⟨⟨haa,hab⟩,⟨hba,hbb⟩⟩ := split_integrable hi
  have hh : meanPair G₁ ν μ = meanPair G₁ μ ν := symmetric_mean hs
  unfold meanPair at *
  rw [Measure.add_prod,Measure.prod_add,Measure.prod_add,
    integral_add_measure (haa.add_measure hab) (hba.add_measure hbb),
    integral_add_measure haa hab,integral_add_measure hba hbb,hh]
  ring

theorem drop_bad (hs : ∀ p, G₁ p.swap = G₁ p) (hp : ∀ p, 0 ≤ G₁ p)
    (hi : Integrable G₁ ((μ+ν).prod (μ+ν))) (he : ∀ᵐ v ∂ν, (∫ w, G₁ (v,w) ∂(μ+ν)) ≤ B) :
    meanPair G₁ (μ+ν) (μ+ν) ≤ meanPair G₁ μ μ + 2*ν.real univ*B := by
  obtain ⟨_,⟨hba,hbb⟩⟩ := split_integrable hi
  have hi' : Integrable G₁ (ν.prod (μ+ν)) := by rw [Measure.prod_add]; exact hba.add_measure hbb
  have hl : meanPair G₁ ν (μ+ν) ≤ ν.real univ*B := by
    rw [meanPair,integral_prod _ hi']
    exact (integral_mono_ae hi'.integral_prod_left (integrable_const _) he).trans_eq
      (by rw [integral_const,smul_eq_mul])
  have hm : meanPair G₁ ν (μ+ν) = meanPair G₁ μ ν + meanPair G₁ ν ν := by
    rw [← symmetric_mean (ν := ν) (μ := μ) hs]
    unfold meanPair
    rw [Measure.prod_add,integral_add_measure hba hbb]
  rw [split_mean hs hi]
  have hn : 0 ≤ meanPair G₁ ν ν := integral_nonneg hp
  linarith only [hl,hm,hn]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem mean_zero_of_ae {P Q : Velocity → Prop} (hp : ∀ᵐ v ∂μ, P v)
    (hq : ∀ᵐ w ∂ν, Q w) (hz : ∀ v w, P v → Q w → G₁ (v,w) = 0) :
    meanPair G₁ μ ν = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,
    Measure.quasiMeasurePreserving_snd.ae hq] with p hv hw
  exact hz p.1 p.2 hv hw

end Packets

end FengWangKac.Boltzmann

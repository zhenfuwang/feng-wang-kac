import FengWangKac.BoltzmannTiltProjection

/-! # Separating the centered entropy production from the low energy mean -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}

def lowPrice (n : ℕ) (b : Angular) (P L C M d : ℝ) :=
  P * (d + (n:ℝ)⁻¹) + projectionCost b L C M * √(2*d)

theorem low_flux (hγ : VerySoft γ) (hw : SoftPart b₀ γ W K) (hs : SmallChanges W)
    (hz : Below W M) (hm : 0 ≤ M) (hf : LogSlice f c C a A L)
    (hn : 2 ≤ n) (hS : Sector S R₀) (hx : SectorLaw S x₀)
    (hh : normalizedEntropy x₀ (tensorDensity f) ≤ d) (k : Fin n)
    (hP : 0 ≤ C₀) (hp : production W x₀ f k ≤ C₀ * entropyScale x₀ f) :
    (n:ℝ)⁻¹ * flux W x₀ f ≤ lowPrice n b₀ C₀ L C M d := by
  have hF := hx.entropy hS hf.density hf.bounds
  have hc := (hf.density.pos 0).le.trans (hf.bounds.upper_const 0)
  have hb : 0 < projectionCost b₀ L C M :=
    add_pos_of_nonneg_of_pos (mul_nonneg (lowCost_nonneg b₀ hf.logControl.nonneg hm)
      (radialEnvelope_pos hc).le) one_pos
  have hπ := marginal_test_bound hx.symmetric hF hf.density hn k
    (measurable_projection hf.density hf.continuous.measurable W) hb
    (fun v => (low_projection hf hγ hw hs hz hm v).trans (le_add_of_nonneg_right zero_le_one))
    ((pairIntegrable_of_bounded hw.bounded hf.density.integrable).projection_mass hf.density) hh
  have he : (n:ℝ)⁻¹ * flux W x₀ f =
      production W x₀ f k + marginalMean x₀ k (projection W f) := by
    rw [production,sub_add_cancel,normalization,flux,mul_assoc]
  rw [he]
  exact add_le_add (hp.trans (mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) hP)) hπ

theorem energy_complement (M : ℝ) (W : Rate) :
    Below ((energyCut M).compl.keep W) M := by
  intro z hz
  have h : ¬ M ≤ pairSize z.1 := (energyCut M).compl.support hz
  exact (lt_of_not_ge h).le

end Tilt

end Matching

end FengWangKac.Boltzmann

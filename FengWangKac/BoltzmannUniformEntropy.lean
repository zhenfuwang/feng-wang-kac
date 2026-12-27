import FengWangKac.BoltzmannUniformL1

/-! # Finiteness of relative entropy under a positive lower comparison of references -/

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

namespace Uniformization
variable {Φ₀ : Pair → ℝ} {ρ₁ ρ₂ : Measure Pair} {m₁ : ℕ → Measure Velocity}
variable {curve curve' : ℝ → Measure Velocity} {ι : Type*} {weights : ι → ℝ} {laws : ι → Measure Velocity}

theorem density_floor_entropy {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x-y ≤ x*log (x/y) := by
  rcases hx.eq_or_lt with rfl|hx
  · simpa using hy.le
  have h := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [Real.log_div hy.ne' hx.ne',sub_mul (y/x),div_mul_cancel₀ _ hx.ne'] at h
  rw [Real.log_div hx.ne' hy.ne']
  linarith

theorem density_ceiling_entropy {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (ha : 0 < a) (hz : a*y ≤ z) :
    x*log (x/z) ≤ x*log (x/y) - x*log a := by
  rcases hx.eq_or_lt with rfl|hx
  · simp
  have hp := (mul_pos ha hy).trans_le hz
  have he := Real.log_le_log (mul_pos ha hy) hz
  rw [Real.log_mul ha.ne' hy.ne'] at he
  rw [← mul_sub,Real.log_div hx.ne' hp.ne',Real.log_div hx.ne' hy.ne']
  exact mul_le_mul_of_nonneg_left (by linarith) hx.le

theorem transfer_entropy {H : Configuration n → ℝ} (h : EntropyPair F G)
    (hi : Integrable H) (hm : ∫ V, H V = 1) (ha : 0 < a) (he : ∀ V, a*G V ≤ H V) :
    EntropyPair F H := by
  have hh : ∀ᵐ V, 0 < H V := h.pos.mono fun V hv => (mul_pos ha hv).trans_le (he V)
  refine ⟨h.nonneg,hh,h.mass,hm,?_⟩
  have hF := h.integrable_left
  have hf := hF.aemeasurable
  refine integrable_of_le_of_le (hf.mul (hf.div hi.aemeasurable).log).aestronglyMeasurable
    ?_ ?_ (hF.sub hi) (h.integrable.sub (hF.mul_const (log a)))
  · exact (h.nonneg.and hh).mono fun _ hv => density_floor_entropy hv.1 hv.2
  · exact (h.nonneg.and h.pos).mono fun V hv => density_ceiling_entropy hv.1 hv.2 ha (he V)

theorem transfer_product (h : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (hg : PositiveDensity g) (ha : 0 < a) (he : ∀ v, a*f v ≤ g v) :
    EntropyPair F (tensorDensity g) := by
  refine transfer_entropy h (tensorDensity_integrable hg.integrable)
    (tensorDensity_mass_one hg.mass) (pow_pos ha n) ?_
  intro V
  have hu := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => (mul_pos ha (hf.pos (V i))).le) (fun i _ => he (V i))
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    tensorDensity] using hu

end Uniformization

end FengWangKac.Boltzmann

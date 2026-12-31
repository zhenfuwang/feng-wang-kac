import FengWangKac.BoltzmannRadialTraceEndpoints

/-! # Summing the collision estimates along an angular grid -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RadialTrace
open Fisher RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}
variable {p₁' p₂' α₂ θ₂' θ₃ z'₀ z'₁ z'₂ J₀' a₂ a₃ u₁ u₂ F₀ F₂ F₃ G₀ G₂ G₃ h₂ h₃ : ℝ}
variable {U₀' : Frame} {S₀ : Shell} {x₁ : Event} {n₂ : ℕ}

def fraction (i n : ℕ) := (i:ℝ)/n

theorem frac_zero (n : ℕ) : fraction 0 n = 0 := by simp [fraction]

theorem frac_self (hn : 0 < n) : fraction n n = 1 := by
  exact div_self (by positivity)

theorem frac_inside (hn : 0 < n) (hi : i ≤ n) : fraction i n ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold fraction; positivity,(div_le_one (by positivity : 0 < (n:ℝ))).mpr
    (Nat.cast_le.mpr hi)⟩

theorem frac_step (n i : ℕ) : fraction (i+1) n - fraction i n = (n:ℝ)⁻¹ := by
  unfold fraction
  rw [← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,one_div]

def sampleValue (f : Velocity → ℝ) (S : Shell) (n : ℕ) (z : Arc) (i : ℕ) :=
  value f S (point (fraction i n) z)

def sampleSlope (γ : ℝ) (f : Velocity → ℝ) (S : Shell) (n : ℕ) (z : Arc) (i : ℕ) :=
  radialSlope γ f S (point (fraction i n) z)

def gridCharge (γ : ℝ) (f : Velocity → ℝ) (S : Shell) (n i : ℕ) (z : Arc) :=
  ENNReal.ofReal (shellJump f S (edge (fraction i n) (fraction (i+1) n) z)) +
    (arcCost γ f S 0 1 z + arcCost γ f S 0 (fraction (i+1) n) z +
      arcCost γ f S (fraction (i+1) n) 1 z)

theorem grid_meas (hf : Measurable f) (γ : ℝ) (S : Shell) (n i : ℕ) :
    Measurable (gridCharge γ f S n i) :=
  ((jump_meas hf S).comp (edge_meas _ _)).ennreal_ofReal.add
    (((arcCost_meas hf _ _ _ _).add (arcCost_meas hf _ _ _ _)).add (arcCost_meas hf _ _ _ _))

theorem tax_le (hf : PositiveDensity f) (hg : VerySoft γ) (S : Shell) (s t : ℝ) (z : Arc) :
    ENNReal.ofReal (Radial.tax (value f S (point s z)) (value f S (point t z))
      (radialSlope γ f S (point s z)) (radialSlope γ f S (point t z))) ≤ arcCost γ f S s t z := by
  unfold arcCost edge
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (radialCost_bound hf hg _ _ _)

theorem grid_step (hf : PositiveDensity f) (hg : VerySoft γ) (S : Shell) (hn : 0 < n)
    (i : ℕ) (z : Arc) :
    ENNReal.ofReal (Radial.step n i (sampleValue f S n z) (sampleSlope γ f S n z)) ≤
      gridCharge γ f S n i z := by
  simp only [Radial.step,sampleValue,sampleSlope,frac_zero,frac_self hn,gridCharge]
  refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
  exact ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans
    (add_le_add (tax_le hf hg S 0 1 z) (tax_le hf hg S 0 (fraction (i+1) n) z)))
    (tax_le hf hg S (fraction (i+1) n) 1 z))

def shellExcess (ε : ℝ) (f : Velocity → ℝ) (S : Shell) (p : Directions) :=
  Radial.excess ε (value f S p.1) (value f S p.2)

theorem grid (hf : PositiveDensity f) (hg : VerySoft γ) (S : Shell) (hn : 0 < n)
    (he : 0 < ε) (hu : ε ≤ 1/4) (z : Arc) :
    ENNReal.ofReal (shellExcess ε f S (edge 0 1 z)) ≤
      ENNReal.ofReal (Radial.weight ε) * ∑ i ∈ Finset.range n, gridCharge γ f S n i z := by
  have hp (i : ℕ) : 0 < sampleValue f S n z i := product_pos hf _
  have hh := Radial.chain hp (sampleSlope γ f S n z) he hu n
  have hv := ENNReal.ofReal_le_ofReal hh
  rw [ENNReal.ofReal_mul (Radial.weight_pos he).le,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => Radial.step_nn hp _ n i)] at hv
  refine le_trans ?_ (hv.trans (mul_le_mul_left'
    (Finset.sum_le_sum fun i _ => grid_step hf hg S hn i z) _))
  simp only [shellExcess,edge,sampleValue,frac_zero,frac_self hn,le_refl]

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

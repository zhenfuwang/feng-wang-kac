import FengWangKac.BoltzmannRadialTraceGrid

/-! # The angular integral of the excess over the allowed fractional drop -/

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

def unitPrice (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (S : Shell) (A l D : ℝ) (n : ℕ) :=
  ENNReal.ofReal (turnPrice b A*((n:ℝ)⁻¹)^2*(S.2:ℝ)) * shellAction f S +
    (radialPrice b γ f S A l D + radialPrice b γ f S A l D + radialPrice b γ f S A l D)

theorem gridCharge_bound (hf : LogSlice f c C a A L) (γ : ℝ) (S : Shell)
    (hb : PowerAngles b β ν₀ (π/2) l D) (ha : ν₀ < α) (hn : 0 < n) (hi : i < n) :
    surface univ * (∫⁻ z, gridCharge γ f S n i z ∂arcLaw b α) ≤ unitPrice b γ f S α l D n := by
  have hm := hf.continuous.measurable
  have hv := hb.exponent.1.trans ha
  have hu := frac_inside hn (show i+1 ≤ n from hi)
  have hs : fraction i n < fraction (i+1) n :=
    sub_pos.mp (by rw [frac_step]; positivity)
  have hh := arc_jump hf S hb ha hs
  rw [frac_step] at hh
  unfold gridCharge unitPrice
  rw [lintegral_add_left (f := fun z => ENNReal.ofReal (shellJump f S
      (edge (fraction i n) (fraction (i+1) n) z))) ((jump_meas hm S).comp
        (edge_meas _ _)).ennreal_ofReal,
    lintegral_add_left (f := fun z => arcCost γ f S 0 1 z + arcCost γ f S 0 (fraction (i+1) n) z)
      ((arcCost_meas hm _ _ _ _).add (arcCost_meas hm _ _ _ _)),
    lintegral_add_left (arcCost_meas hm _ _ _ _),mul_add,mul_add (surface univ),
    mul_add (surface univ)]
  exact add_le_add hh (add_le_add (add_le_add
    (arcCost_bound hm γ S hb hv (by rw [sub_zero]; exact right_mem_Icc.mpr zero_le_one))
    (arcCost_bound hm γ S hb hv (by rwa [sub_zero])))
    (arcCost_bound hm γ S hb hv ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩))

theorem grid_integral (hf : LogSlice f c C a A L) (hg : VerySoft γ) (S : Shell)
    (hb : PowerAngles b β ν₀ (π/2) l D) (ha : ν₀ < α) (hn : 0 < n)
    (he : 0 < ε) (hu : ε ≤ 1/4) :
    surface univ * (∫⁻ z, ENNReal.ofReal (shellExcess ε f S (edge 0 1 z)) ∂arcLaw b α) ≤
      ENNReal.ofReal (Radial.weight ε) * (n * unitPrice b γ f S α l D n) := by
  refine (mul_le_mul_left' (lintegral_mono (grid hf.density hg S hn he hu)) _).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finset_sum _ (f := fun i => gridCharge γ f S n i)
      (fun _ _ => grid_meas hf.continuous.measurable _ _ _ _),
    mul_left_comm,Finset.mul_sum]
  refine mul_le_mul_left' ?_ _
  have hh := Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
    gridCharge_bound hf γ S hb ha hn (Finset.mem_range.mp hi))
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hh

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

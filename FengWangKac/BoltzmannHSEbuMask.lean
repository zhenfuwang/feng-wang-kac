import FengWangKac.BoltzmannHSEbtScale

/-! # Measurability and absolute integration at a sharp velocity-dependent angular mask -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical
def exterior (b : Angular) (L A r : ℝ) (x : Velocity) (p : Pair) :=
  opened b L A r ‖x-p.2‖ (incoming p)

theorem exterior_part (b : Angular) (L A r : ℝ) (x : Velocity) :
    Part (exterior b L A r x) b := by
  refine ⟨?_,fun _ _ => ⟨opened_nn _ _ _ _ _ _ _,opened_le _ _ _ _ _ _ _⟩⟩
  have hm : Measurable (fun p : Event => ‖x-p.1.2‖) :=
    (measurable_const.sub (measurable_snd.comp measurable_fst)).norm
  have hh : Measurable (fun p : Event => A*r/‖x-p.1.2‖) := measurable_const.div hm
  exact Measurable.ite (measurableSet_lt measurable_const hm)
    (Measurable.ite (measurableSet_lt hh (measurable_arccos.comp measurable_cosine))
      (b.measurable.comp measurable_cosine) measurable_const) measurable_const

def masked (b : Angular) (L A r γ : ℝ) (ψ f : Velocity → ℝ) (x y : Velocity) (p : Pair) :=
  product f f p * portion (exterior b L A r x) γ ψ y p

theorem masked_eq (b : Angular) (L A r γ : ℝ) (ψ f : Velocity → ℝ)
    (x y v w : Velocity) :
    masked b L A r γ ψ f x y (v,w) =
      f v*f w * pulse b L A r ‖x-w‖ γ ψ y v w := rfl

theorem masked_meas (hf : Density f) (hp : Probe r ψ)
    (b : Angular) (L A γ : ℝ) (x y : Velocity) :
    Measurable (masked b L A r γ ψ f x y) :=
  (product_measurable hf).mul ((exterior_part b L A r x).measurable hp γ y)

theorem masked_int (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (L A : ℝ) (x y : Velocity) :
    Integrable (masked b L A r γ ψ f x y) := by
  have he := (hf.fee_joint hγ).integrable.const_mul (G/r)
  refine he.mono' (masked_meas hf.basic hp b L A γ x y).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  have hh : |portion (exterior b L A r x) γ ψ y p| ≤ fee γ p/r*G :=
    abs_integral_le_integral_abs.trans ((exterior_part _ _ _ _ _).expected hb hp γ y p).le
  rw [masked,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf.basic.pair_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hh (hf.basic.pair_nonneg _)).trans_eq (by ring)

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

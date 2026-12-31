import FengWangKac.BoltzmannHSEbkSlope

/-! # Signed oscillation after waiting a short scale-dependent interval -/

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


namespace Patch
variable (H₀ : Patch u ν₀ X α t τ)

def remainder (K A L k r : ℝ) :=
  H₀.base.quotient / K^3 * (8/K) +
    exp (-(H₀.base.drag K*k)) + k * H₀.priceAt L A r

theorem scalar (hs : Separation K A L r) (hR : 8*K*r ≤ R) (hh : ‖h‖ ≤ r)
    (h₀ : t ≤ s) (h₁ : s ≤ a) (h₂ : a ≤ τ) :
    maximum X (gap r h) u a ≤
      (H₀.base.echo K * (8/K) * (H₀.M*R^α))/H₀.base.drag K +
      exp (-(H₀.base.drag K*((a-s)/r^ν₀))) * (H₀.M*R^α) +
      ((a-s)*H₀.balanceAt L A r R) / r^ν₀ := by
  have hr := hs.positive
  have hK := hs.band
  have hr' : r ≤ 8*K*r := by nlinarith
  have hR' := hr.trans_le (hr'.trans hR)
  have hp := probe_gap hr hh
  have hX := H₀.base.high
  have hM := H₀.size
  have hY := H₀.base.echo_pos hK
  have ht' := H₀.start.trans h₀
  have ht : Icc s a ⊆ Ici 0 := fun _ hz => ht'.trans hz.1
  have hl := (maximum_lip H₀.base.path hp hX).mono ht
  have hb (z) (hz : z ∈ Icc s a) : |maximum X (gap r h) u z| ≤ 1 := by
    have hf := H₀.base.path.density z (ht hz)
    rw [maximum,abs_of_nonneg (height_nn hf hp hX)]
    exact height_unit hf hp hX
  have hi : IntegrableOn (fun _ : ℝ => H₀.balanceAt L A r R) (Ioc s a) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  have he := scaled_bound h₁ hl hb (H₀.base.drag_pos hK)
    (by positivity : 0 < r^ν₀) (by positivity : 0 ≤ H₀.base.echo K * (8/K) * (H₀.M*R^α))
    hi (ae_of_all _ fun _ => H₀.balance_nn hs hR') (H₀.slope_ae hs hR hh h₀ h₂)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le h₁] at he
  have hm := (maximum_gap H₀.base.path hr hh hX ht').trans
    (H₀.bound ⟨h₀,h₁.trans h₂⟩ hr (hr'.trans hR))
  exact he.trans (add_le_add_right
    (add_le_add_left (mul_le_mul_of_nonneg_left hm (exp_pos _).le) _) _)

theorem waited (hs : Separation K A L r) (hR : 8*K*r ≤ R) (hh : ‖h‖ ≤ r)
    (hk : 0 < k) (h₀ : t ≤ a-k*r^ν₀) (h₂ : a ≤ τ) :
    maximum X (gap r h) u a ≤ H₀.remainder K A L k r * (H₀.M*R^α) +
      k * H₀.sourceAt * r^(3+ν₀) := by
  have hr := hs.positive
  have he := H₀.scalar hs hR hh h₀ (sub_le_self _ (by positivity)) h₂
  rw [sub_sub_cancel,mul_div_cancel_right₀ _ (by positivity : r^ν₀ ≠ 0),
    H₀.base.echo_eq hs.band] at he
  refine he.trans_eq ?_
  unfold balanceAt remainder
  field_simp
  ring

end Patch
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

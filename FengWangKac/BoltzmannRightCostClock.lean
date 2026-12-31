import FengWangKac.BoltzmannRightCostBound

/-! # From one-sided time integrals to durations of mass concentration -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightCost
open MassTime
open RightPeak CapMass LocalMass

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
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
variable {F₂ : ℝ → ℝ} {z₂ β₁' σ₁' γ₃ : ℝ}

def Clock (Z : ℝ → ℝ) (s T α B : ℝ) : Prop :=
  IntegrableOn Z (Ioc s T) ∧ (∀ t, 0 ≤ Z t) ∧
    ∀ d ∈ Ioc (0:ℝ) (T-s), (∫ y in Ioc s (s+d), Z y) ≤ B*d^α

theorem Clock.subinterval (hh : Clock Z₁ s T α B) (hd : d ∈ Ioc (0:ℝ) (T-s))
    (hτ : s ≤ τ) (ht : τ+H ≤ s+d) (hH : 0 < H) (hK : 0 ≤ K)
    (he : ∀ᵐ t ∂volume.restrict (Ioc τ (τ+H)), X ≤ Z₁ t*K) :
    H*X ≤ B*d^α*K := by
  have h₀ : s+d ≤ T := by linarith only [hd.2]
  have h₁ : Ioc τ (τ+H) ⊆ Ioc s (s+d) := Ioc_subset_Ioc hτ ht
  have h₂ := hh.1.mono_set (Ioc_subset_Ioc_right h₀)
  have hi := h₂.mono_set h₁
  have hx : IntegrableOn (fun _ : ℝ => X) (Ioc τ (τ+H)) := integrableOn_const measure_Ioc_lt_top.ne
  have hl := integral_mono_ae hx.integrable
    (hi.integrable.mul_const K) he
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (le_add_of_nonneg_right hH.le),
    add_sub_cancel_left,smul_eq_mul,integral_mul_const] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right ((setIntegral_mono_set h₂
    (ae_of_all _ hh.2.1) (Eventually.of_forall fun _ hx => h₁ hx)).trans (hh.2.2 d hd)) hK)

theorem Clock.watch (hh : Clock Z₁ s T α B) (hK : 0 < K)
    (he : ∀ᵐ t ∂volume.restrict (Ioc s T), ∀ w, ∀ r ∈ Ioc (0:ℝ) 1,
      exp 1 * Backward.average (u t) w r ≤ Z₁ t * K * (r^2 * r^δ)) :
    Watch u s T δ α (B*K) := by
  intro d hd R hR τ H X hτ hH ht _ hi
  have h₁ : Ioc τ (τ+H) ⊆ Ioc s T := Ioc_subset_Ioc hτ
    (by linarith only [ht,hd.2])
  have hr := hR.1
  have hb : ∀ᵐ t ∂volume.restrict (Ioc τ (τ+H)), X ≤ Z₁ t*(K*R^δ) := by
    filter_upwards [ae_mono (Measure.restrict_mono h₁ le_rfl) he,
      ae_restrict_mem measurableSet_Ioc] with t hh' h
    obtain ⟨w,hw⟩ := hi t (Ioc_subset_Icc_self h)
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
    exact (hw.trans (hh' w R hR)).trans_eq (by ring)
  exact (hh.subinterval hd hτ ht hH (by positivity) hb).trans_eq (by ring)

end RightCost
end FengWangKac.Boltzmann.Continuation.Viscosity

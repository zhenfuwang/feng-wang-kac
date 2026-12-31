import FengWangKac.BoltzmannCappedLossDyadic

/-! # Integrating normalized ball masses separately at every scale -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CappedLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}

open LocalMass LocalMass.Interior LocalMass.Kato
open MassTime (radius_pos radius_one twice)
variable {P₂ : ℕ → ℝ → ℝ} {W₂ : ℕ → ℝ}

/-- The integrable majorants can depend on the scale. The centers can
depend on time and on the scale simultaneously. -/
structure Bills (u : ℝ → Velocity → ℝ) (γ s T : ℝ) (P : ℕ → ℝ → ℝ) : Prop where
  integrable : ∀ i, IntegrableOn (P i) (Ioc s T)
  nonneg : ∀ i, ∀ᵐ t ∂volume.restrict (Ioc s T), 0 ≤ P i t
  mass : ∀ i, ∀ᵐ t ∂volume.restrict (Ioc s T), Mass (u t) γ i (P i t)

def total (γ : ℝ) (P : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  baseCost γ + 2^(-γ)*(∑ i ∈ Finset.range n, P i t)

def sumCost (P : ℕ → ℝ → ℝ) (s T : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ∫ t in Ioc s T, P i t

theorem Bills.restrict (h : Bills u γ s T P₂) (hs : s ≤ s₀) (ht : T₀ ≤ T) :
    Bills u γ s₀ T₀ P₂ := by
  have hp : Ioc s₀ T₀ ⊆ Ioc s T := Ioc_subset_Ioc hs ht
  exact ⟨fun i => (h.integrable i).mono_set hp,fun i =>
    ae_mono (Measure.restrict_mono hp le_rfl) (h.nonneg i),
    fun i => ae_mono (Measure.restrict_mono hp le_rfl) (h.mass i)⟩

theorem Bills.sum_int (h : Bills u γ s T P₂) (n : ℕ) :
    Integrable (fun t => ∑ i ∈ Finset.range n, P₂ i t) (volume.restrict (Ioc s T)) :=
  integrable_finset_sum _ fun i _ => (h.integrable i).integrable

theorem Bills.total (h : Bills u γ s T P₂) (hl : S.Limit φ u) (hs : 0 ≤ s) (n : ℕ) :
    Majorant u γ (cutoff γ (MassTime.radius n)) s T (CappedLoss.total γ P₂ n) := by
  have hi : IntegrableOn (fun _ : ℝ => baseCost γ) (Ioc s T) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine ⟨hi.integrable.add ((h.sum_int n).const_mul _),?_,?_⟩
  · filter_upwards [ae_all_iff.mpr h.nonneg] with y hy
    exact add_nonneg (base_pos γ).le (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => hy i))
  filter_upwards [ae_all_iff.mpr h.mass,ae_restrict_mem measurableSet_Ioc] with y hy hh
  exact from_mass (W₂ := fun i => P₂ i y) (hl.density y (hs.trans hh.1.le)) S.soft hy n

theorem Bills.integral (h : Bills u γ s T P₂) (ht : s ≤ T) (n : ℕ) :
    (∫ t in Ioc s T, CappedLoss.total γ P₂ n t) =
      (T-s)*baseCost γ + 2^(-γ)*sumCost P₂ s T n := by
  have hi : IntegrableOn (fun _ : ℝ => baseCost γ) (Ioc s T) :=
    integrableOn_const measure_Ioc_lt_top.ne
  unfold CappedLoss.total sumCost
  rw [integral_add hi.integrable ((h.sum_int n).const_mul _),
    setIntegral_const,Real.volume_real_Ioc_of_le ht,smul_eq_mul,
    integral_const_mul,integral_finset_sum _ fun i _ => (h.integrable i).integrable]

def slope (γ : ℝ) := (γ+3)*log 2

theorem slope_pos (hγ : VerySoft γ) : 0 < slope γ :=
  mul_pos (by linarith only [hγ.1]) (Real.log_pos one_lt_two)

theorem log_cutoff (hr : 0 < r) (γ : ℝ) (n : ℕ) :
    log (cutoff γ (MassTime.radius n)/r) = slope γ*n-log r := by
  rw [Real.log_div (cutoff_pos (radius_pos n) γ).ne' hr.ne',cutoff,
    Real.log_rpow (radius_pos n),MassTime.radius,Real.log_pow,Real.log_div
      one_ne_zero (by norm_num),Real.log_one]
  unfold slope
  ring

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity

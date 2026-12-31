import FengWangKac.BoltzmannCappedLossMorrey

/-! # Continuity of maximal ball masses and canonical dyadic costs -/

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

def most (f : Velocity → ℝ) (r : ℝ) :=
  sSup (Set.range fun x : Velocity => ∫ v in closedBall x r, f v)

theorem most_le (h : ∀ x : Velocity, (∫ v in closedBall x r, f v) ≤ K) : most f r ≤ K := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨x,rfl⟩
  exact h x

theorem le_most (hf : Density f) (r : ℝ) (x : Velocity) :
    (∫ v in closedBall x r, f v) ≤ most f r := by
  refine le_csSup (s := Set.range fun y : Velocity => ∫ v in closedBall y r, f v) ?_ ⟨x,rfl⟩
  refine ⟨1,?_⟩
  rintro _ ⟨y,rfl⟩
  exact (setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)).trans_eq hf.mass

theorem most_nn (hf : Density f) (r : ℝ) : 0 ≤ most f r :=
  (integral_nonneg hf.nonneg).trans (le_most hf r 0)

theorem most_change (hf : Density f) (hg : Density g) (r : ℝ) :
    most f r ≤ velocityL1 f g + most g r := by
  apply most_le
  intro x
  refine le_trans ?_ (add_le_add_right (le_most hg r x) (velocityL1 f g) |>.trans_eq
    (add_comm _ _))
  rw [← sub_le_iff_le_add',← integral_sub hf.integrable.integrableOn hg.integrable.integrableOn]
  have hi := hf.integrable.sub hg.integrable
  exact (integral_mono hi.integrableOn hi.abs.integrableOn (fun _ => le_abs_self _)).trans
    (setIntegral_le_integral hi.abs (ae_of_all _ fun _ => abs_nonneg _))

theorem continuous_most (hl : S.Limit φ u) (hs : 0 ≤ s) (T r : ℝ) :
    ContinuousOn (fun t => most (u t) r) (Icc s T) := by
  intro t ht
  have ht' := hs.trans ht.1
  have hu : Tendsto (fun y => y) (𝓝[Icc s T] t) (𝓝 t) := nhdsWithin_le_nhds
  have hh : Tendsto (fun y => S.modulus * |y-t|) (𝓝[Icc s T] t) (𝓝 0) := by
    simpa using (hu.sub_const t).abs.const_mul S.modulus
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.dist_eq,abs_le]
  have hy' := hs.trans hy.1
  have h₁ := most_change (hl.density _ hy') (hl.density _ ht') r
  have h₂ := most_change (hl.density _ ht') (hl.density _ hy') r
  rw [velocityL1_comm] at h₂
  have h₃ := hl.lipschitz hy' ht'
  constructor <;> linarith only [h₁,h₂,h₃]

def charge (u : ℝ → Velocity → ℝ) (γ : ℝ) (i : ℕ) (t : ℝ) :=
  most (u t) (MassTime.radius i)/(MassTime.radius i)^(-γ)

theorem charge_nonneg (hl : S.Limit φ u) (ht : 0 ≤ t) (i : ℕ) : 0 ≤ charge u γ i t :=
  div_nonneg (most_nn (hl.density _ ht) _) (Real.rpow_nonneg (radius_pos i).le _)

theorem bills (hl : S.Limit φ u) (hs : 0 ≤ s) (T : ℝ) :
    Bills u γ s T (charge u γ) := by
  refine ⟨fun i => ((continuous_most hl hs T (MassTime.radius i)).div_const
    _).integrableOn_Icc.mono_set Ioc_subset_Icc_self,fun i => ?_,fun i => ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact charge_nonneg hl (hs.trans ht.1.le) i
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  intro x
  rw [charge,div_mul_cancel₀ _ (Real.rpow_pos_of_pos (radius_pos i) (-γ)).ne']
  exact le_most (hl.density _ (hs.trans ht.1.le)) _ _

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity

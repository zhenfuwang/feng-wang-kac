import FengWangKac.BoltzmannAccumulatedCharge

/-! # Spatial estimates between consecutive dyadic radii -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Accumulated
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}
open WindowMass LocalMass.Interior LocalMass.Kato
variable {F₁ Z₂ : ℝ → ℝ} {e W₂ D₂ X₁ H₃ ζ₀ : ℝ}
open MassTime (radius_pos radius_one twice)

local notation "dy" => MassTime.radius

theorem mass_mono (hf : Density f) (hrs : r ≤ s) (x : Velocity) :
    mass f r x ≤ mass f s x :=
  setIntegral_mono_set hf.integrable.integrableOn (ae_of_all _ hf.nonneg)
    (ae_of_all _ fun _ h => closedBall_subset_closedBall hrs h)

theorem peak_mono (hl : S.Limit φ u) (hj : 0 < j) (ht : 0 ≤ t)
    (hs : s ∈ Ioc (0:ℝ) 1) (hrs : r ≤ s) :
    peak (u t) j r ≤ peak (u t) j s := by
  apply peak_le
  intro x
  have hx := bracket_pos x
  exact (mul_le_mul_of_nonneg_left (mass_mono (hl.density _ ht) hrs x)
    (by positivity : 0 ≤ (bracket x ^ j)^3)).trans (le_peak hj hl ht hs x)

theorem pressure_mono (hf : Density f) (hk : 0 < κ) (hr : 0 < r)
    (hs : r ≤ s) (x : Velocity) : pressure f s κ x ≤ pressure f r κ x := by
  refine integral_mono (cut_int hf hk (hr.trans_le hs) x) (cut_int hf hk hr x) (fun v => ?_)
  unfold LocalMass.Interior.cut
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (hr.trans_le (le_max_left _ _)) (max_le_max hs le_rfl) (neg_nonpos.mpr hk.le))
    (hf.nonneg _)

theorem factor (γ : ℝ) (n : ℕ) : dy (n+1)^γ = 2^(-γ) * dy n ^ γ := by
  rw [← twice n,Real.mul_rpow (by norm_num) (radius_pos _).le,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _).ne',one_mul]

theorem shell (hl : S.Limit φ u) (hj : 0 < j) (ht : 0 ≤ t)
    (hs : r ∈ Icc (dy (n+1)) (dy n)) (hp : ∀ x, pressure (u t) (dy n) (-γ) x ≤ B)
    (hB : 0 ≤ B) :
    Controls (u t) γ j r (B+2^(-γ)*(dy n^γ * peak (u t) j (dy n))) := by
  have hf := hl.density _ ht
  have hk : 0 < -γ := by linarith only [S.soft.2]
  have hr := radius_pos (n+1)
  rw [← mul_assoc,← factor]
  constructor
  · intro x
    refine (pressure_mono hf hk hr hs.1 x).trans ?_
    have hi := CriticalTrace.increment hf hk hr x
    rw [MassTime.twice,neg_neg] at hi
    refine hi.trans (add_le_add (hp x) (mul_le_mul_of_nonneg_left ?_
      (Real.rpow_nonneg hr.le γ)))
    exact (le_mul_of_one_le_left (mass_nn hf _ x) (one_le_pow₀
      (Real.one_le_rpow (bracket_ge_one x) hj.le))).trans
        (le_peak hj hl ht ⟨radius_pos n,radius_one n⟩ x)
  intro x
  have hx := bracket_pos x
  have hm := mass_nn hf r x
  refine le_add_of_nonneg_of_le hB (mul_le_mul
    (Real.rpow_le_rpow_of_nonpos hr hs.1 (by linarith only [hk] : γ ≤ 0))
    ?_ ?_ (Real.rpow_nonneg hr.le γ))
  · exact (le_peak hj hl ht ⟨hr.trans_le hs.1,hs.2.trans (radius_one n)⟩ x).trans
      (peak_mono hl hj ht ⟨radius_pos n,radius_one n⟩ hs.2)
  · change 0 ≤ (bracket x ^ j)^3 * mass (u t) r x
    positivity

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity

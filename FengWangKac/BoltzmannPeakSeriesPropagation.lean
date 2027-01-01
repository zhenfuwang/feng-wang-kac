import FengWangKac.BoltzmannPeakSeriesUniform
import FengWangKac.BoltzmannLeftPeakGlobal

/-! # Backward control of clipped kinetic losses from a single terminal potential -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace PeakSeries
open Appendix.Regularized LocalMass LocalMass.Interior LocalMass.Kato
open Fisher Fisher.LocalCap
open Higher (basis)
open LogPeak MassTime
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ p q G z₁ z₂ : ℝ} {X₀ : ℕ → Velocity} {V₀ : ℕ → ℝ}

open Comparison

theorem from_budget (hf : Density f) (hγ : VerySoft γ) (hν : 0 < ν₀)
    (he : κ = -(γ+ν₀)) (hk : 0 < κ) (hr : 0 < r) (hM : 0 < M)
    (hh : Budget f r κ P) :
    CappedLoss.Bound f γ M (M*r^γ*(r^3*Morrey.price γ)+r^(-ν₀)*P) := by
  intro x
  have hm := hf.measurable
  have hx := expectedReflection ((Morrey.scaled_price hγ hr).scale
    (by positivity : 0 ≤ M*r^γ)) x
  have ht : Expected volume (Interior.cut f x κ r) P := ⟨cut_int hf hk hr x,hh x⟩
  refine (hx.add (ht.scale (by positivity : 0 ≤ r^(-ν₀)))).mono (by fun_prop) (fun v =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_min (hf.nonneg _) hM.le)) ?_
  intro v
  by_cases hd : ‖x-v‖ < r
  · rw [norm_sub_rev v]
    exact le_add_of_le_of_nonneg (Morrey.local_loss hr (min_le_right _ _) hd γ)
      (mul_nonneg (by positivity) (cut_nn hf _ _ _ _))
  have hu := le_of_not_gt hd
  rw [norm_sub_rev] at hu
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (localPower_nonneg _ _)) ?_
  rw [Interior.cut,max_eq_right hu,mul_comm (f v),← mul_assoc]
  refine mul_le_mul (show ‖v-x‖^γ ≤ r^(-ν₀)*‖v-x‖^(-κ) from ?_) (min_le_left _ _)
    (le_min (hf.nonneg _) hM.le) (by positivity)
  rw [show γ = -ν₀+ -κ by linarith,Real.rpow_add (hr.trans_le hu)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr hu (neg_nonpos.mpr hν.le))
    (by positivity)

def factor : ℝ := 2*(1+8*48^3)

theorem factor_pos : 0 < factor := by unfold factor; positivity

theorem backward_constant (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 < κ) :
    ∃ c > (0:ℝ), ∀ ⦃s T r B : ℝ⦄, 0 ≤ s → s ≤ T → 0 < r → 1 ≤ B →
      Budget (u T) r κ B → (T-s)*B ≤ c*r^ν₀ →
      ∀ t ∈ Icc s T, Budget (u t) r κ (factor*B) := by
  have hν : ν₀ < 1 := by linarith only [S.soft.1,he,hk]
  have hu : κ ≤ 3 := by linarith only [S.soft.1,he,hb.exponent.1]
  obtain ⟨G,hg⟩ := LocalMass.charges hb hν
  obtain ⟨H,h₀⟩ := Kato.tilt 3
  let F := Kato.fee γ ν₀ G H factor
  have hF : 0 ≤ F := Kato.fee_nonneg S.soft (zero_le_one.trans hg.size)
    (zero_le_one.trans h₀.size) factor_pos.le ν₀
  refine ⟨1/2/(F+1),by positivity,?_⟩
  intro s T r B hs ht hr hB h hτ
  have hv : 2*(1+8*48^3*B) ≤ factor*B := by unfold factor; linarith
  apply Kato.backward hl hb hg hν hk.le hu he h₀ le_rfl (zero_le_one.trans hB) hv hr hs ht _ h
  have hh : Kato.fee γ ν₀ G H (factor*B)*(T-s) = (T-s)*B*F := by
    unfold F Kato.fee
    ring
  rw [hh]
  refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg (sub_nonneg.mpr ht) (zero_le_one.trans hB))).trans ?_
  refine (mul_le_mul_of_nonneg_right hτ (by positivity : 0 ≤ F+1)).trans_eq ?_
  field_simp

end PeakSeries
end FengWangKac.Boltzmann.Continuation.Viscosity

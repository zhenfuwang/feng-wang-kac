import FengWangKac.BoltzmannHSLmVariation

/-! # Uniform integrability of the weak rate against the approximating pair laws -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



open Packets (variation)
open Relaxation (radialCost)

theorem singular_pair (hf : LogSlice f c C a A L) (hγ : VerySoft γ) (hα : VerySoft α)
    (he : γ ≤ α) (hb : Expected volume (fun v => f v^3) B) :
    Expected volume (fun p => (speed p ^ (α+2))^2 * product f f p) (radialCost γ B) := by
  have hs (v) := Relaxation.singular_mean hf.density hf.continuous.measurable hα hb v
  have hh : radialCost α B ≤ radialCost γ B := by
    unfold radialCost
    linarith only [radial_mono hγ hα he]
  have hn : 0 ≤ radialCost γ B := by
    refine (integral_nonneg ?_).trans ((hs 0).le.trans hh)
    exact fun w => mul_nonneg (sq_nonneg _) (hf.density.pos _).le
  have hi : Expected volume f 1 := ⟨hf.density.integrable,hf.density.mass.le⟩
  have hu := hi.scale hn
  rw [mul_one] at hu
  rw [Measure.volume_eq_prod]
  refine Fisher.Temporal.joint ?_ (fun p => ?_) hu (ae_of_all _ (fun v => ?_))
  · have hm := hf.continuous.measurable
    exact ((continuous_speed.measurable.pow_const _).pow_const _).mul
      ((hm.comp measurable_fst).mul (hm.comp measurable_snd))
  · exact mul_nonneg (sq_nonneg _) ((Density.of_slice hf).pair_nonneg p)
  dsimp only
  have hc := ((hs v).trans hh).scale (hf.density.pos v).le
  rw [mul_comm] at hc
  convert hc using 1
  funext w
  dsimp only [product]
  ring

namespace Scheme

variable (S : Scheme b γ f)

def weakBudget (K : ℝ) :=
  (K*(b.betaTwo + S.extra.betaTwo))^2 * radialCost γ (Fisher.cubicCap f)

theorem variation_square (hd : ContDiff ℝ 2 ψ) (hK : Curvature ψ K) (n : ℕ) (ht : 0 ≤ t) :
    Expected volume (fun p =>
      variation (S.law n) (exponent γ n) ψ p ^ 2 * product (S.path n t) (S.path n t) p)
      (S.weakBudget K) := by
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht
  have h := singular_pair hs S.soft (S.kinetic n) (exponent_range S.below n).1.le
    (S.cubic n ht)
  have hm := hs.continuous.measurable
  have hn := (S.densities n ht).pair_nonneg
  refine (h.scale (sq_nonneg _)).mono
    (((Packets.variation_meas _ _ hd.continuous).pow_const _).mul
      ((hm.comp measurable_fst).mul (hm.comp measurable_snd)))
    (fun p => mul_nonneg (sq_nonneg _) (hn p)) (fun p => ?_)
  have hh := pow_le_pow_left₀ (norm_nonneg _) (S.variation_bound hd hK n p) 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow] at hh
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (hn p)

end Scheme

end Continuation.Viscosity
end FengWangKac.Boltzmann

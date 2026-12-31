import FengWangKac.BoltzmannHSUfRebuild

/-! # Quantitative recovery of a limit from successive dyadic differences -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

def dyadic (h : ℝ) (n : ℕ) := h*(1/2:ℝ)^n

theorem dyadic_pos (hp : 0 < h) (n : ℕ) : 0 < dyadic h n := by unfold dyadic; positivity

theorem dyadic_mem (hh : h ∈ Ioc (0:ℝ) 1) (n : ℕ) : dyadic h n ∈ Ioc (0:ℝ) 1 :=
  ⟨dyadic_pos hh.1 _,(mul_le_of_le_one_right hh.1.le
    (pow_le_one₀ (by norm_num) (by norm_num))).trans hh.2⟩

theorem dyadic_limit (hp : 0 < h) : Tendsto (dyadic h) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (dyadic_pos hp)⟩
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul h

theorem dyadic_succ (h : ℝ) (n : ℕ) : dyadic h (n+1) = dyadic h n / 2 := by
  unfold dyadic
  rw [pow_succ]
  ring

def series (M σ : ℝ) := M / (1-(1/2:ℝ)^σ)

theorem ratio_lt (hσ : 0 < σ) : (1/2:ℝ)^σ < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) hσ

theorem series_nonneg (hM : 0 ≤ M) (hσ : 0 < σ) : 0 ≤ series M σ :=
  div_nonneg hM (sub_nonneg.mpr (ratio_lt hσ).le)

theorem recover (hh : h ∈ Ioc (0:ℝ) 1) (hσ : 0 < σ) (hl : Tendsto H (𝓝[>] 0) (𝓝 L))
    (hi : ∀ p ∈ Ioc (0:ℝ) 1, |H p - H (p/2)| ≤ M*p^σ) :
    |H h - L| ≤ series M σ*h^σ := by
  have hv (n : ℕ) : |H h - H (dyadic h n)| ≤ series M σ * (h^σ - (dyadic h n)^σ) := by
    induction n with
    | zero => simp [dyadic]
    | succ n ih =>
      rw [dyadic_succ]
      refine (abs_sub_le _ (H (dyadic h n)) _).trans ((add_le_add ih
        (hi _ (dyadic_mem hh n))).trans_eq ?_)
      have hs : series M σ * (1-(1/2:ℝ)^σ) = M :=
        div_mul_cancel₀ _ (sub_pos.mpr (ratio_lt hσ)).ne'
      rw [show dyadic h n/2 = dyadic h n*(1/2) by ring,
        Real.mul_rpow (dyadic_pos hh.1 n).le (by norm_num)]
      linarith only [congrArg (fun c : ℝ => c*(dyadic h n)^σ) hs]
  have he := dyadic_limit hh.1
  have hc : Continuous (fun x : ℝ => x^σ) :=
    continuous_id'.rpow_const fun _ => Or.inr hσ.le
  have ho : Tendsto (fun n => (dyadic h n)^σ) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.zero_rpow hσ.ne'] using
      (hc.tendsto (0:ℝ)).comp (he.mono_right nhdsWithin_le_nhds)
  have hj := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := H h)).sub (hl.comp he)).abs
    (((tendsto_const_nhds (x := h^σ)).sub ho).const_mul (series M σ))
    (Eventually.of_forall hv)
  simpa only [sub_zero] using hj

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann

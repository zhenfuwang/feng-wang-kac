import FengWangKac.SharpLowerGenerator
import FengWangKac.SharpFirstBudget

/-! # Removing the energy cutoff from the weak equation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}
variable {φ ψ : Velocity → ℝ}
variable {v w : Velocity}

theorem cut_bound (hi : Integrable X) (hb : (∫ V, |X V|) ≤ B) (m : ℕ) :
    ‖∫ V, cut m (energy V) * X V‖ ≤ B := by
  refine (norm_integral_le_integral_norm _).trans (le_trans (integral_mono
    ((cut_dominated hi).1 m).norm hi.abs ?_) hb)
  intro V
  dsimp only
  rw [norm_mul,Real.norm_of_nonneg (cut_mem _ _).1,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (cut_mem _ _).2

theorem interval_limit {Z : ℕ → ℝ → ℝ} {Y : ℝ → ℝ} (ht : 0 ≤ t)
    (hi : ∀ m, IntervalIntegrable (Z m) volume 0 t)
    (hb : ∀ m, ∀ s ∈ Ioc 0 t, ‖Z m s‖ ≤ B)
    (he : ∀ s ∈ Ioc 0 t, Tendsto (fun m => Z m s) atTop (𝓝 (Y s))) :
    IntervalIntegrable Y volume 0 t ∧
      Tendsto (fun m => ∫ s in (0:ℝ)..t, Z m s) atTop (𝓝 (∫ s in (0:ℝ)..t, Y s)) := by
  have hm (m : ℕ) := ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    (hi m)).aestronglyMeasurable
  have hc := integrableOn_const (μ := volume) (s := Ioc 0 t) (C := B) measure_Ioc_lt_top.ne
  have hl := (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))).mono he
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    (hc.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) ?_),?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact le_of_tendsto (he s hs).norm (Eventually.of_forall fun m => hb m s hs)
  · simp_rw [intervalIntegral.integral_of_le ht]
    exact tendsto_integral_of_dominated_convergence (fun _ => B) hm hc
      (fun m => (ae_restrict_mem measurableSet_Ioc).mono (hb m)) hl

theorem extended_weak (hP : IsWeakKacSolution P) (ht : 0 ≤ t)
    (hc : ContDiff ℝ ∞ X) (h₀ : Integrable (fun V => X V * P 0 V))
    (h₁ : Integrable (fun V => X V * P t V))
    (hd : ∀ s ∈ Ioc 0 t, Integrable (fun V => kacGenerator X V * P s V) ∧
      (∫ V, |kacGenerator X V * P s V|) ≤ B) :
    IntervalIntegrable (fun s => ∫ V, kacGenerator X V * P s V) volume 0 t ∧
      (∫ V, X V * P t V) = (∫ V, X V * P 0 V) +
        ∫ s in (0:ℝ)..t, ∫ V, kacGenerator X V * P s V := by
  let Z := fun (m : ℕ) s => ∫ V, cut m (energy V) * (kacGenerator X V * P s V)
  have hw (m : ℕ) : IntervalIntegrable (Z m) volume 0 t ∧
      (∫ V, cut m (energy V) * (X V * P t V)) =
        (∫ V, cut m (energy V) * (X V * P 0 V)) + ∫ s in (0:ℝ)..t, Z m s := by
    have hcut := cut_smooth m
    have he (s) : (∫ V, kacGenerator (fun V => cut m (energy V) * X V) V * P s V) = Z m s := by
      apply integral_congr_ae
      filter_upwards [kacGenerator_mul_energy_ae (hcut.differentiable (by simp)) hc] with V hv
      exact congrArg (· * P s V) hv |>.trans (mul_assoc _ _ _)
    have h := (hP.weak _ ((hcut.comp contDiff_energy).mul hc) (cut_compact m).mul_right t ht).2
    simpa only [he,Pi.mul_apply,Function.comp_apply,mul_assoc] using h
  obtain ⟨hi,hz⟩ := interval_limit (Y := fun s => ∫ V, kacGenerator X V * P s V) ht
    (fun m => (hw m).1) (fun m s hs => cut_bound (hd s hs).1 (hd s hs).2 m)
    (fun s hs => (cut_dominated (hd s hs).1).2)
  exact ⟨hi,tendsto_nhds_unique (cut_dominated h₁).2
    (((cut_dominated h₀).2.add hz).congr' (Eventually.of_forall fun m => (hw m).2.symm))⟩

end FengWangKac.Sharp.Lower

import FengWangKac.ParticleDissipationLimitIntegral
import FengWangKac.SharpPowerWeighted
import FengWangKac.SharpTailBasic

/-!
# Removal of the energy cutoff in the global power bound

The spatial costs on bounded sets need only be integrable at almost
every time, with an exceptional set that may depend on the cutoff.
Monotone convergence then gives both spatial and temporal finiteness.
-/

noncomputable section

open Real Set MeasureTheory Filter
open scoped Topology

namespace FengWangKac.Sharp

variable {N : ℕ} {K T A : ℝ}

private theorem energy_eventual (hn : 0 < N) (K : ℝ) (V : Configuration N) :
    ∀ᶠ n : ℕ in atTop, V ∈ lowEnergy (K + n) N := by
  obtain ⟨m,hm⟩ := exists_nat_ge (energy V / N - K)
  filter_upwards [eventually_ge_atTop m] with n hmn
  change energy V ≤ (K + n) * N
  rw [← div_le_iff₀ (by positivity : 0 < (N : ℝ))]
  linarith only [hm,(Nat.cast_le.mpr hmn : (m:ℝ) ≤ n)]

private theorem energy_monotone {D : Configuration N → ℝ} (K : ℝ) (h : 0 ≤ᵐ[volume] D) :
    ∀ᵐ V ∂volume, Monotone fun n : ℕ => (lowEnergy (K + n) N).indicator D V := by
  filter_upwards [h] with V hv n m hnm
  dsimp only
  by_cases he : V ∈ lowEnergy (K + n) N
  · have he' : V ∈ lowEnergy (K + m) N :=
      le_trans he (mul_le_mul_of_nonneg_right
        (add_le_add_left (Nat.cast_le.mpr hnm) K) (Nat.cast_nonneg N))
    rw [indicator_of_mem he,indicator_of_mem he']
  rw [indicator_of_notMem he]
  by_cases hm : V ∈ lowEnergy (K + m) N
  · rw [indicator_of_mem hm]
    exact hv
  rw [indicator_of_notMem hm]

private theorem energy_limit (hn : 0 < N) (K : ℝ) (D : Configuration N → ℝ) :
    ∀ᵐ V ∂volume, Tendsto
      (fun n : ℕ => (lowEnergy (K + n) N).indicator D V) atTop (𝓝 (D V)) := by
  filter_upwards with V
  exact tendsto_const_nhds.congr' ((energy_eventual hn K V).mono fun _ h =>
    (indicator_of_mem h _).symm)

theorem remove_power_cutoff (hn : 0 < N) {D : Configuration N → ℝ}
    (hi : Integrable D) (hD : 0 ≤ᵐ[volume] D)
    (hb : ∀ B, K ≤ B → (∫ V in lowEnergy B N, D V) ≤ A) : (∫ V, D V) ≤ A := by
  refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone
    (fun _ => hi.indicator measurableSet_lowEnergy) hi
    (energy_monotone K hD) (energy_limit hn K D)) ?_
  intro n
  rw [integral_indicator measurableSet_lowEnergy]
  exact hb _ (le_add_of_nonneg_right (Nat.cast_nonneg n))

open ParticleDissipationLimit

theorem remove_dissipation_cutoff (hn : 0 < N) (ht : 0 ≤ T)
    {D : ℝ → Configuration N → ℝ}
    (hD : ∀ᵐ s ∂volume.restrict (Ioc 0 T), 0 ≤ᵐ[volume] D s)
    (hb : ∀ B, K ≤ B →
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), IntegrableOn (D s) (lowEnergy B N)) ∧
      IntervalIntegrable (fun s => ∫ V in lowEnergy B N, D s V) volume 0 T ∧
      (∫ s in (0:ℝ)..T, ∫ V in lowEnergy B N, D s V) ≤ A) :
    (∀ᵐ s ∂volume.restrict (Ioc 0 T), Integrable (D s)) ∧
      IntervalIntegrable (fun s => ∫ V, D s V) volume 0 T ∧
      (∫ s in (0:ℝ)..T, ∫ V, D s V) ≤ A := by
  let μ := volume.restrict (Ioc 0 T)
  let W := fun n : ℕ => fun s => (lowEnergy (K + n) N).indicator (D s)
  let X := fun n s => ∫ V, W n s V
  have h₀ (n : ℕ) := hb (K + n) (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hi : ∀ᵐ s ∂μ, ∀ n, Integrable (W n s) := by
    apply ae_all_iff.mpr
    exact fun n => (h₀ n).1.mono fun _ hs => hs.integrable_indicator measurableSet_lowEnergy
  have hx (n : ℕ) : Integrable (X n) μ ∧ (∫ s, X n s ∂μ) ≤ A := by
    have h := (h₀ n).2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,
      intervalIntegral.integral_of_le ht] at h
    simpa only [X,W,integral_indicator measurableSet_lowEnergy] using h
  have hx' : ∀ n, Integrable (X n) μ := fun n => (hx n).1
  have hw (s : ℝ) (hs : 0 ≤ᵐ[volume] D s) (n : ℕ) : 0 ≤ᵐ[volume] W n s := by
    filter_upwards [hs] with V hv
    change 0 ≤ W n s V
    by_cases h : V ∈ lowEnergy (K + n) N
    · unfold W
      rw [indicator_of_mem h]
      exact hv
    simp [W,h]
  have hpos (n : ℕ) : 0 ≤ᵐ[μ] X n :=
    hD.mono fun s hs => integral_nonneg_of_ae (hw s hs n)
  have hm : ∀ᵐ s ∂μ, Monotone fun n => X n s := by
    filter_upwards [hi,hD] with s hs hs' n m hnm
    exact integral_mono_ae (hs n) (hs m) ((energy_monotone K hs').mono fun _ hv => hv hnm)
  have hf := ae_finite_sup hx' hpos hm (tendsto_const_nhds (x := A)) (fun n => (hx n).2)
  have hs : ∀ᵐ s ∂μ, Integrable (D s) := by
    filter_upwards [hi,hD,hf] with s hi' hn' hf'
    exact integrable_of_finite_sup (hi' ·) (hw s hn') (energy_monotone K hn')
      (energy_limit hn K (D s)) hf'
  have hl : ∀ᵐ s ∂μ, Tendsto (fun n => X n s) atTop (𝓝 (∫ V, D s V)) := by
    filter_upwards [hi,hD,hs] with s hi' hn' hs'
    exact integral_tendsto_of_tendsto_of_monotone hi' hs'
      (energy_monotone K hn') (energy_limit hn K (D s))
  have hI := integrable_of_finite_sup hx' hpos hm hl (lt_of_le_of_lt (iSup_le fun n =>
    ENNReal.ofReal_le_ofReal (hx n).2) ENNReal.ofReal_lt_top)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht, intervalIntegral.integral_of_le ht]
  exact ⟨hs,hI,le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone hx' hI hm hl)
    (fun n => (hx n).2)⟩

end FengWangKac.Sharp

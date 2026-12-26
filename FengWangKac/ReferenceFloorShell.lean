import FengWangKac.ReferenceFloorInitial
import FengWangKac.Cutoff

/-!
# An energy-preserving comparison on a high-energy shell

Swapping the first two coordinates of each velocity preserves the energy
law and the high-energy branch entropy against the Maxwellian. The smooth
test below detects a positive-volume region where that comparison places
much more mass than the reference. No evolution equation is imposed.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.ReferenceFloor

variable {N : ℕ}

def exchange (N : ℕ) : Configuration N ≃ᵐ Configuration N :=
  MeasurableEquiv.arrowCongr' (Equiv.refl (Fin N)) swap.toHomeomorph.toMeasurableEquiv

theorem exchange_apply (V : Configuration N) (i : Fin N) :
    exchange N V i = swap (V i) := rfl

theorem preserving (N : ℕ) : MeasurePreserving (exchange N) :=
  volume_preserving_arrowCongr' (Equiv.refl (Fin N)) swap.toHomeomorph.toMeasurableEquiv
    swap.measurePreserving

theorem exchange_energy (V : Configuration N) : energy (exchange N V) = energy V := by
  simp only [energy_eq, exchange_apply, LinearIsometryEquiv.norm_map]

theorem exchange_maxwellian (V : Configuration N) :
    tensorDensity maxwellian (exchange N V) = tensorDensity maxwellian V := by
  simp only [tensorDensity, exchange_apply, maxwellian, LinearIsometryEquiv.norm_map]

theorem exchange_law (F : Configuration N → ℝ) : PreservesEnergyLaw F (F ∘ exchange N) := by
  intro φ _ hi
  have he : (fun V => φ (energy V) * (F ∘ exchange N) V) =
      (fun V => φ (energy V) * F V) ∘ exchange N := by
    funext V
    simp only [Function.comp_apply, exchange_energy]
  rw [he]
  exact ⟨((preserving N).integrable_comp_emb (exchange N).measurableEmbedding).mpr hi,
    (preserving N).integral_comp (exchange N).measurableEmbedding (fun V => φ (energy V) * F V)⟩

def high (N : ℕ) : Configuration N → ℝ := 1 - energyCutoff (smoothCutoff envelope)

theorem high_range (V : Configuration N) : high N V ∈ Icc (0:ℝ) 1 := by
  have h := smoothCutoff_range envelope (energy V / N)
    (div_nonneg ((Nat.cast_nonneg _).trans (energy_ge_count V)) (Nat.cast_nonneg _))
  exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

theorem exchange_contraction (F : Configuration N → ℝ) (q : ℝ) :
    MaxwellianEntropyContraction (localizedDensity (high N) F q)
      (localizedDensity (high N) (F ∘ exchange N) q) := by
  intro hi
  let g := entropyDensity (localizedDensity (high N) F q) (tensorDensity maxwellian)
  have he : entropyDensity (localizedDensity (high N) (F ∘ exchange N) q)
      (tensorDensity maxwellian) = g ∘ exchange N := by
    funext V
    simp only [g, Function.comp_apply, entropyDensity, localizedDensity, high, Pi.sub_apply,
      Pi.one_apply, energyCutoff, exchange_energy, exchange_maxwellian]
  rw [he, normalizedEntropy, normalizedEntropy, he]
  refine ⟨((preserving N).integrable_comp_emb (exchange N).measurableEmbedding).mpr hi,?_⟩
  exact le_of_eq (congrArg ((N:ℝ)⁻¹ * ·)
    ((preserving N).integral_comp (exchange N).measurableEmbedding g))

def radius := energyThreshold envelope + 2

theorem radius_ge_two : 2 ≤ radius := by
  unfold radius
  linarith [energyThreshold_gt_one envelope_pos]

def shell (V : Configuration N) :=
  smoothTransition (energy V / N - energyThreshold envelope) *
    tensorDensity (fun v => maxwellian v * plateau (radius + 3) v) V

theorem shell_bounds (V : Configuration N) :
    shell V ∈ Icc 0 (tensorDensity maxwellian V) := by
  have h (v : Velocity) : 0 ≤ maxwellian v * plateau (radius + 3) v :=
    mul_nonneg (maxwellian_pos v).le (plateau_bound _ _).1
  refine ⟨mul_nonneg (smoothTransition.nonneg _) (tensorDensity_nonneg h V),?_⟩
  refine (mul_le_of_le_one_left (tensorDensity_nonneg h V)
    (smoothTransition.le_one _)).trans ?_
  exact Finset.prod_le_prod (fun i _ => h (V i))
    (fun i _ => mul_le_of_le_one_right (maxwellian_pos _).le (plateau_bound _ _).2)

theorem shell_continuous (N : ℕ) : Continuous (shell (N := N)) := by
  have ht : Continuous smoothTransition :=
    (show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).continuous
  refine (ht.comp ((continuous_energy.div_const _).sub continuous_const)).mul ?_
  unfold tensorDensity
  exact continuous_finset_prod _ fun i _ =>
    (continuous_maxwellian.mul (plateau_continuous _)).comp (continuous_apply i)

theorem shell_integrable (N : ℕ) : Integrable (shell (N := N)) := by
  refine (tensorDensity_integrable integrable_maxwellian).mono'
    (shell_continuous N).aestronglyMeasurable ?_
  filter_upwards with V
  rw [Real.norm_of_nonneg (shell_bounds V).1]
  exact (shell_bounds V).2

theorem shell_mass_pos (hN : 0 < N) : 0 < ∫ V : Configuration N, shell V := by
  let v : Velocity := EuclideanSpace.single 0 radius
  let V : Configuration N := fun _ => v
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have he : 1 ≤ energy V / N - energyThreshold envelope := by
    rw [le_sub_iff_add_le,le_div_iff₀ hn]
    simp only [energy_eq, V, v, EuclideanSpace.norm_single, Real.norm_eq_abs,
      sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hr : energyThreshold envelope ≤ radius ^ 2 := by
      have h := radius_ge_two
      unfold radius at *
      nlinarith
    linarith only [mul_le_mul_of_nonneg_right hr hn.le]
  refine integral_pos_of_integrable_nonneg_nonzero (shell_continuous N)
    (shell_integrable N) (fun X => (shell_bounds X).1) (x := V) ?_
  rw [shell,smoothTransition.one_of_one_le he,one_mul]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (maxwellian_pos _).ne'
    ((plateau_axis radius_ge_two).trans_ne one_ne_zero)

theorem shell_region {V : Configuration N} (hv : shell V ≠ 0) :
    high N V = 1 ∧ ∀ i, plateau (radius+3) (V i) ≠ 0 := by
  have he : energyThreshold envelope ≤ energy V / N := by
    by_contra! h
    exact hv (by rw [shell,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le),zero_mul])
  refine ⟨by simp [high, energyCutoff, smoothCutoff_zero _ _ he],fun i hi => ?_⟩
  apply hv
  rw [shell, tensorDensity, Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [hi,mul_zero]),mul_zero]

end FengWangKac.ReferenceFloor

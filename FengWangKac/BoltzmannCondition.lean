import FengWangKac.BoltzmannSectorRate

/-! # Conditioning the initial law on a permutation invariant energy set -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}
variable {i l : Fin n}
open scoped ENNReal
variable {R T t : ℝ} {u : ℝ → Velocity → ℝ} {S : Set (Configuration n)}
variable {x : State n} {d M : ℝ} {b : Angular}
variable {K : ℝ} {G : Configuration n → ℝ}

def retained (S : Set (Configuration n)) (F : Configuration n → ℝ) :=
  ∫ V, S.indicator F V

def conditioned (S : Set (Configuration n)) (F : Configuration n → ℝ) (V : Configuration n) :=
  (retained S F)⁻¹ * S.indicator F V

theorem conditioned_mass (h : 0 < retained S F) : (∫ V, conditioned S F V) = 1 := by
  unfold conditioned
  rw [integral_const_mul]
  exact inv_mul_cancel₀ h.ne'

theorem conditioned_entropy (h : 0 < retained S F) (hp : ∀ V, 0 < F V)
    (hx : ⇑x =ᵐ[volume] conditioned S F) :
    normalizedEntropy x F = (n:ℝ)⁻¹ * (-log (retained S F)) := by
  have he : entropyDensity x F =ᵐ[volume] fun V => conditioned S F V * log (retained S F)⁻¹ := by
    filter_upwards [hx] with V hv
    rw [entropyDensity,hv,conditioned]
    by_cases ht : V ∈ S
    · rw [indicator_of_mem ht,mul_div_cancel_right₀ _ (hp V).ne']
    simp [ht]
  rw [normalizedEntropy,integral_congr_ae he,integral_mul_const,conditioned_mass h,one_mul,log_inv]

theorem conditioned_symmetric (K : ℝ) (f : Velocity → ℝ)
    (hx : ⇑x =ᵐ[volume] conditioned (lowEnergy K n) (tensorDensity f)) :
    ExchangeableDensity x := by
  intro ρ
  filter_upwards [hx,(relabel_measurePreserving ρ).quasiMeasurePreserving.ae hx] with V hv hr
  have he : FengWangKac.energy (V ∘ ρ) = FengWangKac.energy V :=
    Equiv.sum_comp ρ (fun i => bracket (V i)^2)
  refine hr.trans (Eq.trans ?_ hv.symm)
  change conditioned _ _ (V ∘ ρ) = _
  simp only [conditioned,Set.indicator,lowEnergy,mem_setOf_eq,he,tensorDensity_permute]

theorem Sector.conditioned_band (hs : Sector S R) (hf : PositiveDensity f)
    (hg : TwoGaussians f c C a A) (hp : 0 < retained S (tensorDensity f))
    (hx : ⇑x =ᵐ[volume] conditioned S (tensorDensity f)) :
    ∃ d M, Band volume S d M x := by
  let B := max |log (gaussianFloor c A R)| |log C|
  have hb : 0 ≤ (n:ℝ)*B := mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))
  have hl : ∀ v, ‖v‖ ≤ R → |log (f v)| ≤ B := fun v hv =>
    log_bound (hg.floor_pos R) ⟨hg.local_floor hv,hg.upper_const v⟩
  have hi := inv_pos.mpr hp
  refine ⟨_,_,mul_pos hi (exp_pos (-(n*B))),
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_self hb)) hi.le,
    (Lp.memLp x).1,?_⟩
  filter_upwards [hx] with V hv
  rw [hv,conditioned]
  constructor
  · intro ht
    rw [indicator_of_mem ht]
    have he := tensor_floor hs hf hl ht
    exact ⟨mul_le_mul_of_nonneg_left he.1 hi.le,mul_le_mul_of_nonneg_left he.2 hi.le⟩
  intro ht
  rw [indicator_of_notMem ht,mul_zero]

end FengWangKac.Boltzmann

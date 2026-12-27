import FengWangKac.BoltzmannLowLaw

/-! # Uniform entropy reduction to a single invariant region -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
local notation "Eₙ" => FengWangKac.energy

theorem LocalSolution.low_identity (hX : LocalSolution W f C a X)
    (h : LocalFrequency W B) (hn : 2 ≤ n) (ht : 0 ≤ t) (hf : GaussianDatum f C a) :
    let K := tailLevel C a
    let S := lowEnergy K n
    let p := retained S (tensorDensity f)
    let y := (h.form hn (pairCap K n)).flow t (hf.low n)
    S.indicator (X t) =ᵐ[volume] fun V => p * y V := by
  intro K S p y
  have he : y = p⁻¹ • restrictEnergy K (X t) := hX.portion_eq hf.decay h hn ht K hf
  have hp : 0 < p := hf.retained_pos hn
  rw [he]
  filter_upwards [Lp.coeFn_smul p⁻¹ (restrictEnergy K (X t)),restrictEnergy_ae K (X t)]
    with V hv hw
  rw [hv,Pi.smul_apply,smul_eq_mul,hw,mul_inv_cancel_left₀ hp.ne']

theorem GaussianCurve.localization (hu : GaussianCurve u T c C a A)
    (h : LocalFrequency W B) (hn : 2 ≤ n) (hX : LocalSolution W (u 0) C a X)
    (ht : t ∈ Icc 0 T) :
    let K := tailLevel C a
    let S := lowEnergy K n
    let z := hu.initial.low n
    let y := (h.form hn (pairCap K n)).flow t z
    SectorLaw S z ∧ SectorLaw S y ∧
      normalizedEntropy z (tensorDensity (u 0)) ≤ 2 * exp (-2 * (n:ℝ)) ∧
      EntropyPair (X t) (tensorDensity (u t)) ∧
      normalizedEntropy (X t) (tensorDensity (u t)) ≤
        normalizedEntropy y (tensorDensity (u t)) + tailError c C a A * exp (-2 * (n:ℝ)) := by
  intro K S z y
  have ht₀ := left_mem_Icc.mpr hu.time
  have hf := hu.initial
  have hs := lowEnergy_sector K n
  have hz : SectorLaw S z := hf.low_law (hu.density _ ht₀) (hu.bounds _ ht₀) hn
  have hy : SectorLaw S y := hz.flow hs hn (h (pairCap K n)) ht.1
  have hp := hu.density t ht
  have hg := hu.bounds t ht
  have hF := hX.law t ht.1
  exact ⟨hz,hy,hf.low_initial (hu.density _ ht₀) hn,hF.entropy_pair hp hg,
    hF.sector_comparison hp hg (hy.entropy hs hp hg) hn (hf.retained_pos hn)
      (hf.retained_bound n).2 (hX.low_identity h hn ht.1 hf)⟩

end FengWangKac.Boltzmann

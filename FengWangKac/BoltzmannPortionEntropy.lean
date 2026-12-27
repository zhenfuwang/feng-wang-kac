import FengWangKac.BoltzmannShortGronwall
import FengWangKac.BoltzmannBoundedSector
import FengWangKac.BoltzmannPortionLaplace

/-! # Exact scaling of relative entropy on invariant energy sets -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

theorem scaled_entropy {p : ℝ} (hp : 0 < p) (hy : SectorLaw S y) (h : EntropyPair y G)
    (he : S.indicator F =ᵐ[volume] fun V => p*y V) :
    p * normalizedEntropy y G =
      (n:ℝ)⁻¹ * (retained S (entropyDensity F G) - p*log p) := by
  have hu : S.indicator (entropyDensity F G) =ᵐ[volume]
      fun V => p * entropyDensity y G V + p * log p * y V := by
    filter_upwards [he,hy.support,h.pos] with V hv hs hg
    by_cases hV : V ∈ S
    · rw [indicator_of_mem hV] at hv ⊢
      rw [entropyDensity,entropyDensity,hv]
      by_cases hz : y V = 0
      · simp [hz]
      rw [mul_div_assoc, log_mul hp.ne' (div_ne_zero hz hg.ne')]
      ring
    have hz := not_ne_iff.mp (mt hs hV)
    simp [hV,entropyDensity,hz]
  unfold normalizedEntropy retained
  rw [integral_congr_ae hu,integral_add (h.integrable.const_mul p)
    (hy.integrable.const_mul (p * log p)),integral_const_mul,integral_const_mul,hy.mass]
  ring

namespace GaussianDatum

theorem bounded_portion (hf : GaussianDatum f C a) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (ht : 0 ≤ t)
    (hm : 0 < retained (lowEnergy R n) (tensorDensity f)) :
    let S := lowEnergy R n
    let p := retained S (tensorDensity f)
    let y := (particleForm hn hw).flow t (hf.portion R n)
    S.indicator (hf.boundedFlow hn hw t) =ᵐ[volume] fun V => p * y V := by
  intro S p y
  have he : y = p⁻¹ • restrictEnergy R (hf.boundedFlow hn hw t) := by
    unfold y GaussianDatum.portion GaussianDatum.boundedFlow
    rw [map_smul,restrict_particle_flow hn hw R ht]
  rw [he]
  filter_upwards [Lp.coeFn_smul p⁻¹ (restrictEnergy R (hf.boundedFlow hn hw t)),
    restrictEnergy_ae R (hf.boundedFlow hn hw t)] with V hv hh
  rw [hv,Pi.smul_apply,smul_eq_mul,hh,mul_inv_cancel_left₀ hm.ne']

theorem portion_entropy (hf : GaussianDatum f C a) (hp : PositiveDensity f)
    (h : TwoGaussians f c C a A) (hn : 2 ≤ n) (hw : W.pair.Bounded K) (ht : 0 ≤ t)
    (hg : PositiveDensity g) (hg' : TwoGaussians g d₀ M B D)
    (hi : EntropyPair (hf.boundedFlow hn hw t) (tensorDensity g)) :
    Tendsto (fun m : ℕ => retained (lowEnergy m n) (tensorDensity f) *
      normalizedEntropy ((particleForm hn hw).flow t (hf.portion m n)) (tensorDensity g))
      atTop (𝓝 (normalizedEntropy (hf.boundedFlow hn hw t) (tensorDensity g))) := by
  have ht' := hf.retained_one hn
  have hu := ((retained_limit hn hi.integrable).sub
    (ht'.mul (ht'.log one_ne_zero))).const_mul (n:ℝ)⁻¹
  simp only [Real.log_one,mul_zero,sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [ht'.eventually (lt_mem_nhds zero_lt_one)] with m hm
  have hs := lowEnergy_sector m n
  have hy := (hf.portion_law hp h hm).flow hs hn hw ht
  exact (scaled_entropy hm hy (hy.entropy hs hg hg') (hf.bounded_portion hn hw ht hm)).symm

end GaussianDatum

end FengWangKac.Boltzmann

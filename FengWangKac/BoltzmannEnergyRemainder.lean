import FengWangKac.BoltzmannEnergyCut

/-! # Control of the unbounded reference partner above the last energy band -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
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

theorem AboveEnergy.zero_on (h : AboveEnergy W m) (hv : highMark m v = 0)
    (hw : highMark m w = 0) (f : Velocity → ℝ) : excess W f (v,w) = 0 := by
  apply h.zero
  by_contra! hh
  have he := eitherMark_one hh
  norm_num [eitherMark,hv,hw] at he

theorem AboveEnergy.centered_on (h : AboveEnergy W m) (hf : PositiveDensity f)
    (hg : TwoGaussians f c C a A) (hw : W.pair.Bounded K) (hn : 2 ≤ n)
    (hv : ∀ i, highMark m (V i) = 0) :
    perParticle (centered W f) V ≤ K * (linearMoment C a * bandTail (a/128) m^16) := by
  have hp : 0 < (n:ℝ) := by
    have : 0 < n := by omega
    positivity
  have he (i j : Fin n) : excess W f (extract i j V) = 0 := h.zero_on (hv i) (hv j) f
  have hz : perParticle (excess W f) V = 0 := by
    simp [perParticle_sum,pairs,he]
  rw [perParticle_centered hn,hz,zero_sub,sampleMean,sampleSum]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.projection hf hg hw (hv i))
  rw [Finset.sum_neg_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  rw [← mul_neg,inv_mul_le_iff₀ hp]
  exact hh

theorem AboveEnergy.production_le (h : AboveEnergy W m) (hf : PositiveDensity f)
    (hg : TwoGaussians f c C a A) (hw : W.pair.Bounded K) (hn : 2 ≤ n)
    (hs : Sector S R) (hx : SectorLaw S x) (hi : FiniteProduction W x f k)
    (hm : 4*(1+R^2) < m) :
    production W x f k ≤ K * (linearMoment C a * bandTail (a/128) m^16) := by
  have hF := hx.entropy hs hf hg
  haveI := particle_law_probability hF.integrable_left hF.nonneg hF.mass
  have hy : Integrable (fun V => x V * perParticle (centered W f) V) := by
    simp only [perParticle,mul_left_comm (x _) (n:ℝ)⁻¹]
    exact (hi.centered_sum hf hn hx.symmetric).1.const_mul _
  rw [entropy_identity hn hf hx.symmetric hi,← perParticle_expectation]
  refine (add_le_of_nonpos_left (neg_nonpos.mpr (dissipation_nonneg hi hf hx.nonneg hn))).trans
    (hx.expected_upper_on hF (Expected.const _ _) hy ?_)
  intro V hv
  refine h.centered_on hf hg hw hn (fun i => ?_)
  have he := pow_le_pow_left₀ (norm_nonneg _) (hs.bounded V hv i) 2
  exact if_neg (by unfold linearEnergy; linarith only [he,hm])

theorem tendsto_bandTail (hd : 0 < δ) :
    Tendsto (fun j : ℕ => bandTail δ (2^j)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop hd))

end FengWangKac.Boltzmann

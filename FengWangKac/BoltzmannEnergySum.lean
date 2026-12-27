import FengWangKac.BoltzmannEnergyIteration

/-! # Removing the final energy cutoff in the production inequality -/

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

theorem OuterTail.sum (hz : OuterTail W γ 1) (h : SoftPart b γ W K)
    (hf : PositiveDensity f) (hg : TwoGaussians f c C a A)
    (hn : 2 ≤ n) (hS : Sector S R) (hx : SectorLaw S x) (k : Fin n)
    (hs : 0 < s) (hd : 0 ≤ D)
    (he : ∀ {W' : Rate} {m : ℝ}, SoftPart b γ W' K → OuterBand W' γ m →
      production W' x f k ≤ D*m^(-s)) :
    production W x f k ≤ energySeries s D := by
  have ht := tendsto_bandTail (show 0 < a/128 from div_pos hg.decay (by norm_num))
  have hu : Tendsto (fun j : ℕ =>
      energySeries s D + K * (linearMoment C a * bandTail (a/128) (2^j)^16))
      atTop (𝓝 (energySeries s D)) := by
    simpa using tendsto_const_nhds (x := energySeries s D) |>.add
      (((ht.pow 16).const_mul (linearMoment C a)).const_mul K)
  refine ge_of_tendsto hu ?_
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_gt_atTop (4*(1+R^2)))] with j hj
  obtain ⟨U,hU,hU',hi⟩ := hz.iterate h hf hg hS hx k hs he j
  refine hi.trans (add_le_add ?_ (hU'.size.production_le hf hg hU.bounded hn hS hx
    (hU.finite_of_bounds hf hg hS hx k) hj))
  exact mul_le_of_le_one_right (energySeries_nonneg hs hd) (sub_le_self _ (by positivity))

def outerProductionCost (b : Angular) (γ ν₀ a C L K : ℝ) :=
  energySeries (angularSaving ν₀) (bandCost (a/128) (bandAmplitude b γ ν₀ a C L) K)

theorem OuterTail.production_le (hz : OuterTail W γ 1) (h : SoftPart b γ W R)
    (hf : LogSlice f c C a A L) (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ θ l D)
    (hn : 2 ≤ n) (hK : 0 ≤ K) (hx : SectorLaw (lowEnergy K n) x) (k : Fin n) :
    production W x f k ≤ outerProductionCost b γ ν₀ a C L K * entropyScale x f := by
  have hs := lowEnergy_sector K n
  have hF := hx.entropy hs hf.density hf.bounds
  have hp := (hz.band le_rfl).bounds hf hγ hb ((energyCut (2*1)).compl.part h)
  have hd := bandCost_nonneg hp.decay hp.pos.le hK
  unfold outerProductionCost
  rw [show ∀ s D E, energySeries s D * E = energySeries s (D*E) from
    fun s D E => by rw [energySeries,energySeries,div_mul_eq_mul_div]]
  refine hz.sum h hf.density hf.bounds hn hs hx k (angularSaving_pos hb.exponent.2)
    (mul_nonneg hd (entropyScale_nonneg hF)) ?_
  intro U m hu hm
  rw [mul_right_comm]
  exact (hm.bounds hf hγ hb hu).production_le hu.bounded hn hK hx hF
    (hu.finite_of_bounds hf.density hf.bounds hs hx k)

end FengWangKac.Boltzmann

import FengWangKac.BoltzmannHardProjection
import FengWangKac.BoltzmannHighParticle

/-! # Integrating the first projection error against the particle marginal -/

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
variable {p : Pair} {z : Event}

namespace SectorLaw

theorem finite (hx : SectorLaw S x) (hs : Sector S M) (hw : W.pair.Bounded L)
    (hf : PositiveDensity f) (h : TwoGaussians f c C a A) (k : Fin n) :
    FiniteProduction W x f k := by
  obtain ⟨_,_,hd⟩ := hx.band
  exact hs.finite_production hw hf (fun v hv =>
    log_bound (h.floor_pos M) (show f v ∈ Icc (gaussianFloor c A M) C from
      ⟨h.local_floor hv,h.upper_const v⟩)) hd k

theorem hard_first (hx : SectorLaw S x) (hs : Sector S M)
    (hf : PositiveDensity f) (h : TwoGaussians f c C a A) (hm : Measurable f)
    (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (k : Fin n) :
    Integrable (fun V => x V * projection (full b γ) f (V k)) := by
  obtain ⟨_,_,hd⟩ := hx.band
  exact hs.bounded_observable hd (measurable_projection hf hm _)
    (fun _ hv => h.hard_projection_bound hf hb hγ hγ' hv) k

theorem high_marginal (hx : SectorLaw S x) (hs : Sector S M)
    (hf : PositiveDensity f) (h : TwoGaussians f c C a A) (hm : Measurable f)
    (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hR : 1 ≤ R) (k : Fin n) :
    marginalMean x k (projection ((full b γ).below (2*R^2)) f) -
      marginalMean x k (projection (full b γ) f) ≤
      2*b.mass * (expectation x (Bmoment R) + (4/a) * windowError C a R) := by
  have hi := (hx.finite hs (hard_bounded hb hγ (2*R^2)) hf h k).first
  have hj := hx.hard_first hs hf h hm hb hγ hγ' k
  have hw := hx.energyWindow_int hs R k
  have ht := hx.integrable.const_mul ((4/a) * windowError C a R)
  rw [marginalMean,marginalMean,← integral_sub hi hj]
  refine (integral_mono_ae (hi.sub hj) ((hw.add'' ht).const_mul (2*b.mass)) ?_).trans_eq ?_
  · filter_upwards [hx.nonneg] with V hv
    have he := mul_le_mul_of_nonneg_left (h.hard_projection hf hm hb hγ hγ' hR (V k)) hv
    dsimp only [Pi.sub_apply]
    linarith only [he]
  rw [integral_const_mul,integral_add hw ht,integral_const_mul,hx.mass,mul_one]
  exact congrArg (fun q => 2*b.mass * (q + (4/a) * windowError C a R))
    (sampleMean_marginal hx.symmetric hw).2.symm

end SectorLaw
end FengWangKac.Boltzmann

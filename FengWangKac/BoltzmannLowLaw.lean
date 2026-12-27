import FengWangKac.BoltzmannCompareSector

/-! # Normalized particle laws confined to a bounded energy sector -/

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

structure SectorLaw (S : Set (Configuration n)) (x : State n) : Prop where
  mass : (∫ V, x V) = 1
  symmetric : ExchangeableDensity x
  band : ∃ d M, Band volume S d M x

namespace SectorLaw

theorem flow (hx : SectorLaw S x) (hs : Sector S R) (hn : 2 ≤ n)
    (hw : W.pair.Bounded L) (ht : 0 ≤ t) : SectorLaw S ((particleForm hn hw).flow t x) := by
  obtain ⟨d,m,hb⟩ := hx.band
  exact ⟨(hs.flow_mass hn hw hb ht).trans hx.mass,flow_exchangeable hn hw ht hx.symmetric,
    d,m,hs.flow_band hn hw hb ht⟩

theorem entropy (hx : SectorLaw S x) (hs : Sector S R) (hf : PositiveDensity f)
    (h : TwoGaussians f c C a A) : EntropyPair x (tensorDensity f) := by
  obtain ⟨_,_,hb⟩ := hx.band
  exact hs.entropy_pair hf h hb hx.mass

theorem integrable (hx : SectorLaw S x) : Integrable ⇑x :=
  Integrable.of_integral_ne_zero (hx.mass.trans_ne one_ne_zero)

theorem nonneg (hx : SectorLaw S x) : ∀ᵐ V ∂volume, 0 ≤ x V := by
  obtain ⟨_,_,hb⟩ := hx.band
  exact hb.nonneg

theorem support (hx : SectorLaw S x) : ∀ᵐ V ∂volume, x V ≠ 0 → V ∈ S := by
  obtain ⟨_,_,hb⟩ := hx.band
  filter_upwards [hb.bounds] with V hv
  exact fun hm => Classical.byContradiction fun hh => hm (hv.2 hh)

end SectorLaw

namespace GaussianDatum

def low (hf : GaussianDatum f C a) (n : ℕ) : State n := hf.portion (tailLevel C a) n

theorem retained_pos (hf : GaussianDatum f C a) (hn : 2 ≤ n) :
    0 < retained (lowEnergy (tailLevel C a) n) (tensorDensity f) :=
  lt_of_lt_of_le (by norm_num) (hf.retained_half hn)

theorem low_law (hf : GaussianDatum f C a) (hp : PositiveDensity f) (h : TwoGaussians f c C a A)
    (hn : 2 ≤ n) : SectorLaw (lowEnergy (tailLevel C a) n) (hf.low n) := by
  have he := hf.portion_ae (tailLevel C a) n
  exact ⟨(integral_congr_ae he).trans (conditioned_mass (hf.retained_pos hn)),
    conditioned_symmetric _ f he,
    (lowEnergy_sector _ n).conditioned_band hp h (hf.retained_pos hn) he⟩

theorem low_initial (hf : GaussianDatum f C a) (hp : PositiveDensity f) (hn : 2 ≤ n) :
    normalizedEntropy (hf.low n) (tensorDensity f) ≤ 2 * exp (-2 * (n:ℝ)) := by
  have ht : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [low,conditioned_entropy (hf.retained_pos hn) (tensorDensity_pos hp.pos) (hf.portion_ae _ n)]
  exact (mul_le_mul_of_nonneg_left (hf.retained_log hn) (by positivity)).trans
    (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ ht))

end GaussianDatum
end FengWangKac.Boltzmann

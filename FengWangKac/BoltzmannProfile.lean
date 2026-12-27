import FengWangKac.BoltzmannConditionalChain
import FengWangKac.BoltzmannEntropyIdentity
import FengWangKac.SharpLabels
import FengWangKac.SharpLocalInfo

/-! # Likelihoods and relative entropies of two exchangeable velocities -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin n} {hf : PositiveDensity f} {a : Velocity → ℝ} {b : Pair → ℝ}
variable {W : Rate} {L C : ℝ}

abbrev reference (hf : PositiveDensity f) : Measure Velocity := hf.law
abbrev pairReference (hf : PositiveDensity f) := (reference hf).prod (reference hf)

theorem pairReference_eq (hf : PositiveDensity f) :
    pairReference hf = weighted volume (product f f) := by
  change (weighted volume f).prod (weighted volume f) =
    ((volume : Measure Velocity).prod volume).withDensity _
  unfold weighted
  rw [prod_withDensity₀ hf.integrable.aemeasurable.ennreal_ofReal
    hf.integrable.aemeasurable.ennreal_ofReal]
  congr 1
  funext p
  exact (ENNReal.ofReal_mul (hf.pos p.1).le).symm

theorem pairReference_integral (hf : PositiveDensity f) (g : Pair → ℝ) :
    (∫ z, g z ∂pairReference hf) = ∫ z, product f f z * g z := by
  rw [pairReference_eq]
  exact integral_weighted (hf.integrable.mul_prod hf.integrable)
    (ae_of_all _ fun z => (product_pos hf z).le) _

theorem pairReference_integrable (hf : PositiveDensity f) (g : Pair → ℝ) :
    Integrable g (pairReference hf) ↔ Integrable (fun z => product f f z * g z) := by
  rw [pairReference_eq]
  exact integrable_weighted (hf.integrable.mul_prod hf.integrable)
    (ae_of_all _ fun z => (product_pos hf z).le) _

theorem pairReference_ae (hf : PositiveDensity f) {p : Pair → Prop} :
    (∀ᵐ z ∂pairReference hf, p z) ↔ ∀ᵐ z ∂volume, p z := by
  rw [pairReference_eq,weighted,ae_withDensity_iff'
    (show AEMeasurable (fun z => ENNReal.ofReal (product f f z)) volume from
      (hf.integrable.mul_prod hf.integrable).aemeasurable.ennreal_ofReal)]
  exact ⟨fun h => h.mono fun z hz => hz (ENNReal.ofReal_pos.mpr (product_pos hf z)).ne',
    fun h => h.mono fun _ hz _ => hz⟩

structure Profile (F : Configuration n → ℝ) (hf : PositiveDensity f)
    (a : Velocity → ℝ) (b : Pair → ℝ) : Prop extends
    TwoLabels (reference hf) (labelRatio F f) a b where
  particle : EntropyPair F (tensorDensity f)
  single : (∫ x, a x * log (a x) ∂reference hf) = blockD F f 1
  pair : (∫ z, b z * log (b z) ∂pairReference hf) = blockD F f 2

theorem profile_exists (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hn : 2 ≤ n) : ∃ a b, Profile F hf a b := by
  obtain ⟨a,b,ht,ma,mb,na,nb,hb,ea,eb,e₁,e₂⟩ := label_tests he hF hf hn
  exact ⟨a,b,⟨⟨ht,hn,ma,mb,na,nb,hb,ea,eb⟩,hF,e₁,e₂⟩⟩

def singleDensity (f a : Velocity → ℝ) (v : Velocity) := f v * a v
def pairDensity (f : Velocity → ℝ) (b : Pair → ℝ) (p : Pair) := product f f p * b p

namespace Profile

theorem information (h : Profile F hf a b) :
    Integrable (fun z => ell (b z) (product a a z)) (pairReference hf) ∧
    (∫ z, ell (b z) (product a a z) ∂pairReference hf) = pairExcess F f := by
  obtain ⟨hi,he⟩ := h.toTwoLabels.pair_info
  exact ⟨hi,he.trans (by rw [h.single,h.pair,pairExcess])⟩

theorem one_cost (h : Profile F hf a b) :
    Integrable (fun z => ell (a z) 1) (reference hf) ∧
    (∫ z, ell (a z) 1 ∂reference hf) = blockD F f 1 :=
  ⟨h.toTwoLabels.one_info.1,h.toTwoLabels.one_info.2.trans h.single⟩

theorem pair_cost (h : Profile F hf a b) :
    Integrable (fun z => ell (b z) 1) (pairReference hf) ∧
    (∫ z, ell (b z) 1 ∂pairReference hf) = blockD F f 2 := by
  simp only [ell,div_one]
  refine ⟨(h.eb.sub h.int_b).add (integrable_const _),?_⟩
  rw [integral_add (h.eb.sub' h.int_b) (integrable_const _),integral_sub h.eb h.int_b,
    h.toTwoLabels.mass_pair,h.pair]
  simp

end Profile
end FengWangKac.Boltzmann

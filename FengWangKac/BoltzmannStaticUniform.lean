import FengWangKac.BoltzmannStaticAbsorb

/-! # One production lower bound for the full large-change rate and every small cutoff -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Static
open JointEntropyPair Sharp Sharp.Rosenthal Sums Matching

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R α r s t d δ ε : ℝ}
variable {f g : Velocity → ℝ} {μ : Measure Velocity} {H P Q : Set Velocity}
variable {V : Configuration n} {S U : Set (Configuration n)} {F G : Configuration n → ℝ}
variable {p : Pair} {E : Set Pair} {J : Pair → ℝ} {σ : Direction} {x : Attempt n}

/-- The cutoff range is independent of the packet scale and of the particle number. -/
def Family (b : Angular) (γ : ℝ) (W : Rate) : Prop :=
  W = largeRate b γ ∨ ∃ ε ∈ Icc (0:ℝ) (1/2), W = largeCut b γ ε

theorem Family.bounded (h : Family b γ W) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) : W.pair.Bounded (largeFrequency b γ 1) := by
  rcases h with rfl|⟨ε,_,rfl⟩
  · exact largeRate_bounded hb hγ
  exact largeCut_bounded hb hγ ε

theorem Family.creates (h : Family b γ W) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hr : 100 ≤ R) :
    Creates W (separated (R/2)) (first R) (second R) (tube R 5) R (creation b γ * R^γ) := by
  rcases h with rfl|⟨ε,he,rfl⟩
  · exact packet_large hb hγ.nonpos hr (by linarith)
  exact packet_creates hb hγ.nonpos hr fun _ hv _ hw _ hσ => belt_cutoff hr hv hw hσ he b γ

def testDensity (C a R : ℝ) (f : Velocity → ℝ) : Configuration (size R) → ℝ :=
  density (tailLevel C a) (separated (R/2)) f

theorem uniform_production (hf : LogSlice f c C a A B)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (hα : 0 < α) :
    ∀ᶠ R in atTop, AtScale (velocityLaw f) R α M → ∀ W, Family b γ W →
      ∀ k : Fin (size R), strength b γ α * intensity γ R ≤
        production W (testDensity C a R f) f k := by
  filter_upwards [eventually_ge_atTop (100:ℝ),
    cost_small hb hγ hα (largeRate_bounded hb hγ).nonneg] with R hr he hd W hw k
  have hn := size_two (show 1 ≤ R by linarith)
  have hh := separated_meas (R/2)
  have ht := tilt_law hh hf hn
  have hl := ht.production_lower hn hf.density hf.datum (hw.bounded hb hγ) hh
    (first_open R).measurableSet (second_open R).measurableSet (tube_remote hr)
    (tube_symmetric R 5) (hw.creates hb hγ hr) k
  have hp : 0 < R := by linarith
  have hm := main_term hb hp hα hd γ
  have hc := he _ ⟨measureReal_nonneg,hd.transverse⟩
  have hs := mul_pos (strength_pos hb γ hα) (intensity_pos γ hp)
  refine le_of_mul_le_mul_left ?_ ht.pos
  refine le_trans (mul_le_mul_of_nonneg_right ht.normalizer.2 hs.le) ?_
  unfold testDensity
  dsimp only at hl
  linarith only [hl,hm,hc]

end Packets.Static

end FengWangKac.Boltzmann

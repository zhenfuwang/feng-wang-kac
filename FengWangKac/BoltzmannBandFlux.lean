import FengWangKac.BoltzmannOuterBand

/-! # Separated and close contributions to the loss and squared logarithm -/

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

def separatedAmplitude (b : Angular) (γ L s : ℝ) :=
  (6*L + 4*L^2)*separatedCost b γ s

theorem separatedAmplitude_nonneg (b : Angular) (γ s : ℝ) (hl : 0 ≤ L) :
    0 ≤ separatedAmplitude b γ L s :=
  mul_nonneg (by positivity) (separatedCost_nonneg _ _ _)

theorem LogSlice.separated_flux (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D) (h : SoftPart b γ W K) (hs : SmallChanges W)
    (hm : 1 ≤ m) (hp : pairSize p ≤ 2*m) (hr : m ≤ 64*speed p^2)
    (hB : separatedAmplitude b γ L (angularSaving ν₀) ≤ B) :
    -Boltzmann.excess W f p ≤ B * bandGrowth (angularSaving ν₀) m ∧
      squareGainLog W f p ≤ B * bandGrowth (angularSaving ν₀) m := by
  have he := h.separated hb hγ hs hm hr
  have hl := hf.logControl.nonneg
  have hn := zero_lt_one.trans_le hm
  have hu := angularEnergy_nonneg W p
  have hx := pairSize_pos p
  have hc := separatedCost_nonneg b γ (angularSaving ν₀)
  have hv (u : ℝ) (hu' : 0 ≤ u) (hw : 2*u ≤ 6*L+4*L^2) :
      u * pairSize p * angularEnergy W p ≤ B * bandGrowth (angularSaving ν₀) m := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hp hu') he hu (by positivity)).trans ?_
    have hh := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hw hc).trans hB)
      (bandGrowth_pos (angularSaving ν₀) hm).le
    exact le_trans (le_of_eq (by unfold bandGrowth; ring)) hh
  constructor
  · rw [← angularExcess_eq hf.density hf.continuous h.axial (h.bounded.integrable p)]
    exact (neg_le.mp (hf.gain_below h.folded h.dominated p)).trans
      (hv (3*L) (by positivity) (by linarith only [sq_nonneg L]))
  exact (le_abs_self _).trans ((hf.square_energy_bound h.folded h.dominated p).trans
    (hv (2*L^2) (by positivity) (by linarith only [hl])))

theorem OuterBand.flux (hz : OuterBand W γ m) (hf : LogSlice f c C a A L)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ θ l D) (h : SoftPart b γ W K)
    (hd : 0 < δ) (hB : separatedAmplitude b γ L (angularSaving ν₀) ≤ B)
    (hC : outerCost γ L b.betaTwo δ ≤ B) (hL : 18*L^2*b.betaTwo ≤ B) (p : Pair) :
    let U := B * bandGrowth (angularSaving ν₀) m * eitherMark m p
    (-Boltzmann.excess W f p) ≤ U + B / bandTail δ m * bothMark m p ∧
      squareGainLog W f p ≤ U + B * (m*√m) * bothMark m p := by
  intro U
  have hn := (separatedAmplitude_nonneg b γ _ hf.logControl.nonneg).trans hB
  have hm := hz.one
  have ht := bandTail_pos δ m
  have hg := bandGrowth_pos (angularSaving ν₀) hm
  have hu : 0 ≤ U := mul_nonneg (mul_nonneg hn hg.le) (eitherMark_nonneg _ _)
  have hv := bothMark_nonneg m p
  have hm' := one_pos.trans_le hm
  by_cases hp : ∃ σ, W (p,σ) ≠ 0
  · obtain ⟨σ,hσ⟩ := hp
    have he := hz.size _ hσ
    rcases le_total m (64*speed p^2) with hr|hr
    · have hh := hf.separated_flux hγ hb h hz.small hm he.2 hr hB
      have hx : B * bandGrowth (angularSaving ν₀) m ≤ U :=
        le_mul_of_one_le_right (by positivity) (eitherMark_one he.1)
      exact ⟨(hh.1.trans hx).trans (le_add_of_nonneg_right (by positivity)),
        (hh.2.trans hx).trans (le_add_of_nonneg_right (by positivity))⟩
    rw [bothMark_one he.1 hr,mul_one,mul_one]
    have hx := hf.outer_gain hγ h hz.small hd (hz.outside _ hσ) he.2
    rw [bandTail,Real.exp_neg,div_inv_eq_mul]
    exact ⟨(neg_le_abs _).trans (hx.trans ((mul_le_mul_of_nonneg_right hC (exp_pos _).le).trans
      (le_add_of_nonneg_left hu))),(le_abs_self _).trans ((hf.band_square hγ h hm he.2).trans
        ((mul_le_mul_of_nonneg_right hL (by positivity)).trans (le_add_of_nonneg_left hu)))⟩
  push Not at hp
  simp only [Boltzmann.excess,squareGainLog,hp,zero_mul,integral_zero,neg_zero]
  constructor <;> positivity

end FengWangKac.Boltzmann

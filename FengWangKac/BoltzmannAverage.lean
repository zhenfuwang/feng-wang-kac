import FengWangKac.BoltzmannDeflection
import FengWangKac.BoltzmannMaster
import FengWangKac.BoltzmannFrequency

/-! # Averaging opposite azimuths before angular integration -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}

variable {b : Angular} {γ ε C : ℝ} {G : Configuration n → ℝ}

variable {W : Rate} {L : ℝ}

def Axial (W : Rate) : Prop :=
  ∀ p σ, W (p,mirror (incoming p) σ) = W (p,σ)

theorem full_axial (b : Angular) (γ : ℝ) : Axial (full b γ) := by
  intro p σ
  have hc : cosine p (mirror (incoming p) σ) = cosine p σ := dot_mirror _ _
  simp only [full,isotropic,hc]

theorem cutoff_axial (b : Angular) (γ ε : ℝ) : Axial (cutoff b γ ε) := by
  intro p σ
  have hc : cosine p (mirror (incoming p) σ) = cosine p σ := dot_mirror _ _
  simp only [cutoff,isotropic,hc]

def average (W : Rate) (i j : Fin n) (G : Configuration n → ℝ) (V : Configuration n) :=
  1/2 * ∫ σ, W (extract i j V,σ) * paired i j G V σ ∂surface

theorem jumpDiff_bound (hg : TestBound G C) (i j : Fin n) (V : Configuration n)
    (σ : Direction) : ‖jumpDiff i j G V σ‖ ≤ 2*C :=
  (norm_sub_le _ _).trans ((add_le_add (hg.value _) (hg.value _)).trans_eq (two_mul _).symm)

theorem average_eq (ha : Axial W) (hw : W.pair.Bounded L) (hg : TestBound G C)
    (i j : Fin n) (V : Configuration n) : average W i j G V = step W i j G V := by
  let p := extract i j V
  let F (σ : Direction) := W (p,σ) * jumpDiff i j G V σ
  let R := mirror (incoming p)
  have hm : Integrable (fun σ => W (p,σ)) surface := hw.integrable p
  have hi : Integrable F surface := by
    simpa only [F,mul_comm] using hm.bdd_mul
      (continuous_jumpDiff hg.smooth.continuous i j V).aestronglyMeasurable
        ⟨2*C,jumpDiff_bound hg i j V⟩
  have hp := mirror_preserving (incoming p)
  have he (σ : Direction) :
      W (p,σ) * paired i j G V σ = F σ + F (R σ) := by
    unfold F R
    rw [ha p σ,paired,mul_add]
  change 1/2 * (∫ σ, W (p,σ) * paired i j G V σ ∂surface) = ∫ σ, F σ ∂surface
  simp_rw [he]
  have hi' : Integrable (fun σ => F (R σ)) surface := hp.integrable_comp_of_integrable hi
  have hR : (∫ σ, F (R σ) ∂surface) = ∫ σ, F σ ∂surface := hp.integral_comp' F
  rw [integral_add hi hi',hR]
  ring

end FengWangKac.Boltzmann

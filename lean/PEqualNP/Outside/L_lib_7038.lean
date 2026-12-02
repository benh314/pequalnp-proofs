import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7038

def PL : List Nat := [2, 4, 7, 11, 19, 21, 24, 32, 35, 37, 44, 52, 57, 63]
def ZL : List Nat := [0, 0, 3, 3, 3, 20, 16, 0, 3, 38, 46, 54, 58, 62, 0, 0, 5, 15, 20, 20, 20, 36, 38, 36, 36, 36, 61, 62, 3, 5, 0, 15, 3, 5, 29, 38, 3, 5, 46, 55, 61, 55, 3, 15, 15, 0, 3, 29, 25, 41, 3, 41, 46, 62, 41, 15, 3, 20, 3, 3, 0, 17, 25, 50, 3, 55, 62, 55, 49, 55, 20, 20, 5, 29, 17, 0, 29, 53, 55, 53, 61, 53, 61, 61, 16, 20, 29, 25, 25, 29, 0, 16, 58, 61, 8, 20, 25, 62, 0, 36, 38, 41, 50, 53, 16, 0, 33, 36, 36, 36, 49, 62, 3, 38, 3, 3, 3, 55, 58, 33, 0, 33, 46, 55, 49, 55, 38, 36, 5, 41, 55, 53, 61, 36, 33, 0, 36, 53, 61, 61, 46, 36, 46, 46, 62, 61, 8, 36, 46, 36, 0, 36, 61, 62, 54, 36, 55, 62, 55, 53, 20, 36, 55, 53, 36, 0, 61, 62, 58, 61, 61, 41, 49, 61, 25, 49, 49, 61, 61, 61, 0, 61, 62, 62, 55, 15, 55, 61, 62, 62, 55, 61, 62, 62, 61, 0]
def pt (a : Fin 14) (i : Fin 6) : Bool := (PL.getD a.val 0).testBit i.val
def zp (a b : Fin 14) (i : Fin 6) : Bool := (ZL.getD (a.val * 14 + b.val) 0).testBit i.val

theorem ones : ∀ a : Fin 14, Nat.testBit ((3723238612 : Nat) + (2602155437 : Nat) * 4294967296) (∑ i : Fin 6, if pt a i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pairs : ∀ a b : Fin 14, a ≠ b → Nat.testBit ((3723238612 : Nat) + (2602155437 : Nat) * 4294967296) (∑ i : Fin 6, if zp a b i then 2 ^ (i : Nat) else 0) = false ∧ ∀ i : Fin 6, zp a b i = pt a i ∨ zp a b i = pt b i := by
  decide +kernel

end PEqualNP.Outside.L_lib_7038

theorem PEqualNP.Outside.L_lib_7038 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3723238612 : Nat) + (2602155437 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hcov⟩ := h
  have hex : ∀ a : Fin 14, ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if PEqualNP.Outside.L_lib_7038.pt a i then 1 else 0) :=
    fun a => (hcov (PEqualNP.Outside.L_lib_7038.pt a)).mp (PEqualNP.Outside.L_lib_7038.ones a)
  choose f hf hfit using hex
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    obtain ⟨hz0, hz⟩ := PEqualNP.Outside.L_lib_7038.pairs a b hne
    have h1 : ∀ i : Fin 6, f a i = (2 : Fin 3) ∨ f a i = (if PEqualNP.Outside.L_lib_7038.zp a b i then 1 else 0) := by
      intro i
      rcases hz i with h | h
      · rw [h]
        exact hfit a i
      · rw [h, hab]
        exact hfit b i
    have h2 := (hcov (PEqualNP.Outside.L_lib_7038.zp a b)).mpr ⟨f a, hf a, h1⟩
    have h3 : true = false := h2.symm.trans hz0
    exact Bool.noConfusion h3
  have hc := Finset.card_le_card_of_injOn (s := Finset.univ) (t := cover) f (fun a _ => hf a) (fun a _ b _ h => hinj h)
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

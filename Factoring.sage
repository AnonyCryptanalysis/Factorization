# EPKE (Additive Exponent Blinding) Experiment Driver

"""
This script reproduces the single–variable Coppersmith stage used in our paper’s EPKE experiments,
with paper-consistent notation: p,q,N,e, d_p,d_q, r_p,r_q, d'_p,d'_q, k,ℓ,k',ℓ', and Ã (A_tilde).

## Requirements
- SageMath >= 10.6 (for ZZ, QQ, inverse_mod, PolynomialRing, etc.)
- Flatter (LLL) installed and available on PATH as `flatter`

## How to run
- Edit `table_config` to choose `(n_bits, e_bits, r_bits, i_bits, m, t)` rows.
- Run the script with Sage (`sage -python script.py`) or inside a Sage shell.


## Outputs
- For each config row: average LLL time over 10 runs and number of successes (ROOT found).
- You can log ROOT bit-size, lattice dimension, and timing per run if needed.


"""



import subprocess
import time
from time import process_time
import os
import re


def AMM(a, p):
    """
    Return the two square roots of a mod p (odd prime) if they exist, else [].
    """
    a = ZZ(a) % p
    if a == 0:
        return [0]
    # Legendre symbol: a is a residue iff a^((p-1)/2) == 1 mod p
    if pow(a, (p-1)//2, p) != 1:
        return []  # no square root

    # factor p-1 = q * 2^s, with q odd
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1

    # find a quadratic non-residue z
    z = 2
    while pow(z, (p-1)//2, p) != p-1:
        z += 1

    # initialize
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1)//2, p)

    while t != 1:
        # find least i in [1..m-1] with t^(2^i) == 1
        i = 1
        t2i = pow(t, 2, p)
        while t2i != 1:
            t2i = pow(t2i, 2, p)
            i += 1
            if i == m:
                return []  # should not happen if a is a residue

        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        t = (t * b * b) % p
        c = (b * b) % p
        m = i

    x = r
    return [x, (-x) % p]





def run_epke_experiment(n_bits, e_bits, r_bits, i_bits, m, t):
    global l_time, success
   
    # Step 1: Key and parameters
    BITLEN_pq = (n_bits // 2) - 1
    while True:
        P = next_prime(ZZ.random_element(2^BITLEN_pq, 2^(BITLEN_pq + 1)))
        Q = next_prime(ZZ.random_element(2^BITLEN_pq, 2^(BITLEN_pq + 1)))
        N = P * Q
        if N.nbits() == n_bits:
            break
            
    
    phiN = (P - 1)*(Q - 1)
    while True:
        e = next_prime(ZZ.random_element(2^(e_bits - 1), 2^e_bits))
        if gcd(e, phiN) == 1 :
            break
    dp = inverse_mod(e, P - 1)
    dq = inverse_mod(e, Q - 1)
    rp = ZZ.random_element(2^(r_bits - 1), 2^r_bits)
    rq = ZZ.random_element(2^(r_bits - 1), 2^r_bits)
    dp_blinded = dp + rp * (P - 1)
    dq_blinded = dq + rq * (Q - 1)

    # Step 2: Split MSBs and LSBs
    dp_L = dp_blinded % (2^i_bits)
    dp_M = (dp_blinded - dp_L)//2^i_bits
    dq_L = dq_blinded % (2^i_bits)
    dq_M = (dq_blinded - dq_L)//2^i_bits

    # Step 3: A_tilde and k', l' recovery
    A_tilde = ceil((2^(2*i_bits) * e^2 * dp_M * dq_M) / N)
    k_prime = (e * dp_blinded-1) // (P - 1)
    l_prime = (e * dq_blinded-1) // (Q - 1)
    
    
    
    
    k = (e * dp-1) // (P - 1)
    l = (e * dq-1) // (Q - 1)    
    
    print("Difference between k_prime*l_prime and A_tilde: ",  k_prime*l_prime - A_tilde)
    
    a = (1 - A_tilde*(N-1) )%e
    #print(a, (+k+l)%e, 'HERE')
    inv4   = inverse_mod(4, e)         # 4^{-1} mod e
    invNm1 = inverse_mod(N - 1, e)     # (N-1)^{-1} mod e
    
    
    b = ( (a * a) * inv4 + invNm1 * (a - 1)) % e
    
    
    A= AMM( b, e)
    
    inv2   = inverse_mod(2, e)
   
    
    print("Recovering k using AMM: ", (k - a*inv2)%e in A)
    
    
    eIN = inverse_mod(e, A_tilde)
    
    BD = floor((A_tilde)^(0.24)) #0.24
    
    
    d = floor(rp/BD)
    print("Bit size of exhaustive search:", d.nbits())
    
    R.<x> = QQ[]
    
    f = x + k*eIN + d*BD
    ROOT = rp - d*BD
    
    X = ZZ.random_element(ROOT + 1, 2 * ROOT)
    
    LatticeMatrix = Matrix(ZZ, m + t, m + t)
    
    
    
    
    for row in range(m + 1):
        shifted = (f^row *  A_tilde^(m-row))
        #print(shifted(x0)%(k1^m))
        shifted = shifted(x * X)
        shifted = R(shifted)
        for col in range(m + t):
            coeff = shifted.coefficient(col)  # coefficient of x^col
            LatticeMatrix[row, col] = ZZ(coeff)      # ensure it's an integer
    
    
    for j in range(1,  t):
        shifted = (f^m *  x^j)
        shifted = shifted(x * X)
        shifted = R(shifted)
        for col in range(m + t):
            coeff = shifted.coefficient(col)  # coefficient of x^col
            LatticeMatrix[m+j, col] = ZZ(coeff)      # ensure it's an integer  
            
    
    
    
    input_file = "input.txt"
    output_file = "output.txt"
    
    with open(input_file, "w") as f:
        f.write("[")  
        for i, row in enumerate(LatticeMatrix):
            f.write("[{}]".format(" ".join(map(str, row))))  
            if i < (LatticeMatrix.nrows() - 1):
                f.write("\n ")  
        f.write("\n]\n")         


    start_time = time.perf_counter()
    
    
    try:
        subprocess.run(["flatter", input_file, output_file], check=True)
        #print(f"Command 'flatter {input_file} {output_file}' executed successfully.")
        
    except subprocess.CalledProcessError as e:
        print(f"Error occurred: {e}")
        
        
        
        
    l_time += time.perf_counter() - start_time
    
    
    
    

    # --- read only the first numeric row from 'output.txt' ---
    row0 = None
    with open(output_file, "r") as f:
     for line in f:
        nums = re.findall(r"-?\d+", line)   # handles spaces, [ ], negatives
        if nums:
            row0 = [ZZ(n) for n in nums]
            break

    if row0 is None:
      raise ValueError("No numeric row found in flatter output")

    # --- build g from that first row only ---
    # (x already from: R.<x> = QQ[] above)
    cols = min(len(row0), m + t)  # don’t overrun if basis is narrower
    g = sum((QQ(row0[j]) / (QQ(X)**j)) * x**j for j in range(cols))
    roots = g.roots()
    if(g(ROOT)==0):
       success = success + 1
       
            

    
    
    

global l_time, success


# Format: (n_bits, e_bits, r_bits, i_bits, m, t)
table_config = [
    (1024, 64, 32, 336, 3,3),
    (1024, 43, 64, 347,19,19), 
    (1024, 17, 128, 347,18, 18), 
    (2048, 149, 32, 665,2,2),
    (2048, 128, 64, 677,3,3),
    (2048, 85, 128, 697,17,17), 
    (3072, 235, 32, 1008, 2, 2),
    (3072, 213, 64, 1014, 2, 2),
    (3072, 171, 128, 1032, 5,5),
]

# Run and print result for each setting

success = 0
for config in table_config:
 l_time = 0
 for _ in range(10):
 
 
    n_bits, e_bits, r_bits, i_bits, m, t = config
    
    result = run_epke_experiment(n_bits, e_bits, r_bits, i_bits, m, t)
    
 print("\n\nAverage LLL time", round(l_time/10,3), "Number of success", success)
    
 print('---------------------------------------------')   
    



